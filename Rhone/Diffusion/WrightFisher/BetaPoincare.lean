/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/


module

public import Rhone.Diffusion.WrightFisher.Selection.StrictEnergy

/-!
# Polynomial Beta Poincare inequality

Source: saumard2018_weighted_poincare, Thm 6, eq. (22), p. 9, pp. 10–11. -/

@[expose] public section

namespace Rhone.Diffusion

open MeasureTheory Polynomial Set

theorem beta_polynomial_poisson_exists
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (p : ℝ[X]) :
    ∃ q : ℝ[X], ∀ x : ℝ,
      wfSelectionMutationGenerator 0 a b (fun z => q.eval z) x =
        p.eval x - ∫ y, p.eval y ∂ProbabilityTheory.betaMeasure a b := by
  have := ProbabilityTheory.isProbabilityMeasureBeta ha hb
  have hlin (u v : ℝ[X]) (α β : ℝ) (x : ℝ) :
      wfSelectionMutationGenerator 0 a b (fun z => (C α * u + C β * v).eval z) x =
        α * wfSelectionMutationGenerator 0 a b (fun z => u.eval z) x +
          β * wfSelectionMutationGenerator 0 a b (fun z => v.eval z) x := by
    simp only [wfSelectionMutationGenerator]
    rw [wfGenerator_eval (C α * u + C β * v), wfGenerator_eval u, wfGenerator_eval v]
    rw [Polynomial.deriv (C α * u + C β * v), Polynomial.deriv u, Polynomial.deriv v]
    simp only [derivative_add, derivative_C_mul, eval_add, eval_mul, eval_C]
    ring
  have hmono : ∀ n : ℕ, ∃ q : ℝ[X], ∃ c : ℝ, ∀ x : ℝ,
      wfSelectionMutationGenerator 0 a b (fun z => q.eval z) x = x ^ n - c := by
    intro n
    induction n with
    | zero =>
      refine ⟨0, 1, fun x => ?_⟩
      rw [wfSelectionMutationGenerator, wfGenerator_eval, Polynomial.deriv]
      simp
    | succ n ih =>
      obtain ⟨q, c, hq⟩ := ih
      let T : ℝ := (n : ℝ) + a + b
      have hT : T ≠ 0 := by dsimp [T]; positivity
      have hn : (n : ℝ) + 1 ≠ 0 := by positivity
      refine ⟨C (((n : ℝ) + a) / T) * q +
        C (-(2 / (((n : ℝ) + 1) * T))) * X ^ (n + 1),
        ((n : ℝ) + a) / T * c, fun x => ?_⟩
      rw [hlin, hq, wfSelectionMutationGenerator_monomial]
      simp only [wfMomentRate, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one,
        neg_zero, zero_mul]
      dsimp only [T]
      field_simp [hT, hn]
      ring
  have hrepr : ∀ r : ℝ[X], ∃ q : ℝ[X], ∃ c : ℝ, ∀ x : ℝ,
      wfSelectionMutationGenerator 0 a b (fun z => q.eval z) x = r.eval x - c := by
    intro r
    induction r using Polynomial.induction_on' with
    | add r s hr hs =>
      obtain ⟨u, c, hu⟩ := hr
      obtain ⟨v, d, hv⟩ := hs
      refine ⟨u + v, c + d, fun x => ?_⟩
      have he := hlin u v 1 1 x
      simp only [map_one, one_mul] at he
      rw [he, hu, hv, eval_add]
      ring
    | monomial n α =>
      obtain ⟨u, c, hu⟩ := hmono n
      refine ⟨C α * u, α * c, fun x => ?_⟩
      have he := hlin u 0 α 0 x
      simp only [map_zero, zero_mul, add_zero] at he
      rw [he, hu, eval_monomial]
      ring
  obtain ⟨q, c, hq⟩ := hrepr p
  have hi : Integrable (fun x => p.eval x) (ProbabilityTheory.betaMeasure a b) := by
    have hr : (ProbabilityTheory.betaMeasure a b).restrict (Icc (0 : ℝ) 1) =
        ProbabilityTheory.betaMeasure a b :=
      Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.2 (betaMeasure_Icc_compl a b))
    rw [← hr]
    exact p.continuous.continuousOn.integrableOn_compact isCompact_Icc
  have hz := integral_wfSelectionMutationGenerator_betaMeasure ha hb q
  simp_rw [hq] at hz
  rw [integral_sub hi (integrable_const c)] at hz
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at hz
  have hc : c = ∫ x, p.eval x ∂ProbabilityTheory.betaMeasure a b := by linarith
  exact ⟨q, fun x => by rw [hq, hc]⟩

theorem integral_beta_weighted_shiftedGenerator
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (p : ℝ[X]) :
    (∫ x, x * (1 - x) * wfSelectionMutationGenerator 0 (a + 1) (b + 1)
      (fun z => p.eval z) x ∂ProbabilityTheory.betaMeasure a b) = 0 := by
  have hanti : ∀ r : ℝ[X], ∃ u : ℝ[X], u.derivative = r := by
    intro r
    induction r using Polynomial.induction_on' with
    | add r s hr hs =>
      obtain ⟨u, hu⟩ := hr
      obtain ⟨v, hv⟩ := hs
      exact ⟨u + v, by rw [derivative_add, hu, hv]⟩
    | monomial n c =>
      refine ⟨monomial (n + 1) (c / (n + 1 : ℝ)), ?_⟩
      rw [derivative_monomial_succ, div_mul_cancel₀ _ (by positivity)]
  obtain ⟨u, hu⟩ := hanti (X * (1 - X) * p.derivative)
  have he (x : ℝ) : wfSelectionMutationGenerator 0 a b (fun z => u.eval z) x =
      x * (1 - x) * wfSelectionMutationGenerator 0 (a + 1) (b + 1)
        (fun z => p.eval z) x := by
    simp only [wfSelectionMutationGenerator, wfGenerator_eval, Polynomial.deriv, hu,
      derivative_mul, derivative_sub, derivative_one, derivative_X, eval_mul,
      eval_add, eval_sub, eval_one, eval_X, eval_zero]
    ring
  have hz := integral_wfSelectionMutationGenerator_betaMeasure ha hb u
  simpa only [he] using hz

theorem beta_polynomial_generator_bochner
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (p : ℝ[X]) :
    4 * (∫ x, (wfSelectionMutationGenerator 0 a b (fun z => p.eval z) x) ^ 2
      ∂ProbabilityTheory.betaMeasure a b) =
      (a + b) * (∫ x, x * (1 - x) * (p.derivative.eval x) ^ 2
        ∂ProbabilityTheory.betaMeasure a b) +
      ∫ x, (x * (1 - x)) ^ 2 * (p.derivative.derivative.eval x) ^ 2
        ∂ProbabilityTheory.betaMeasure a b := by
  have := ProbabilityTheory.isProbabilityMeasureBeta ha hb
  have hbeta : wrightMeasureSel 0 a b = ProbabilityTheory.betaMeasure a b := by
    simp [wrightMeasureSel]
  have hi (f : ℝ → ℝ) (hf : Continuous f) :
      Integrable f (ProbabilityTheory.betaMeasure a b) := by
    have hr : (ProbabilityTheory.betaMeasure a b).restrict (Icc (0 : ℝ) 1) =
        ProbabilityTheory.betaMeasure a b :=
      Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.2 (betaMeasure_Icc_compl a b))
    rw [← hr]
    exact hf.continuousOn.integrableOn_compact isCompact_Icc
  have hAc (c d : ℝ) (r : ℝ[X]) : Continuous (fun x =>
      wfSelectionMutationGenerator 0 c d (fun z => r.eval z) x) := by
    simp only [wfSelectionMutationGenerator, wfGenerator_eval, Polynomial.deriv]
    fun_prop
  let r : ℝ[X] := C (1 / 2) * (X * (1 - X) * p.derivative.derivative +
    (C a * (1 - X) - C b * X) * p.derivative)
  have hr (x : ℝ) : r.eval x =
      wfSelectionMutationGenerator 0 a b (fun z => p.eval z) x := by
    rw [wfSelectionMutationGenerator, wfGenerator_eval, Polynomial.deriv]
    simp only [r, eval_mul, eval_C, eval_add, eval_sub, eval_X, eval_one]
    ring
  have hrd (x : ℝ) : r.derivative.eval x =
      wfSelectionMutationGenerator 0 (a + 1) (b + 1)
        (fun z => p.derivative.eval z) x - (a + b) / 2 * p.derivative.eval x := by
    rw [wfSelectionMutationGenerator, wfGenerator_eval, Polynomial.deriv]
    simp only [r, derivative_add, derivative_mul, derivative_sub,
      derivative_C, derivative_one, derivative_X, eval_mul, eval_add, eval_sub,
      eval_C, eval_zero, eval_one, eval_X]
    ring
  let U : ℝ → ℝ := fun x => x * (1 - x) * p.derivative.eval x *
    wfSelectionMutationGenerator 0 (a + 1) (b + 1) (fun z => p.derivative.eval z) x
  let E : ℝ → ℝ := fun x => x * (1 - x) * (p.derivative.eval x) ^ 2
  let H : ℝ → ℝ := fun x => (x * (1 - x)) ^ 2 * (p.derivative.derivative.eval x) ^ 2
  have hUi : Integrable U (ProbabilityTheory.betaMeasure a b) :=
    hi _ (((continuous_id.mul (continuous_const.sub continuous_id)).mul
      p.derivative.continuous).mul (hAc (a + 1) (b + 1) p.derivative))
  have hEi : Integrable E (ProbabilityTheory.betaMeasure a b) := hi _ (by dsimp [E]; fun_prop)
  have hHi : Integrable H (ProbabilityTheory.betaMeasure a b) := hi _ (by dsimp [H]; fun_prop)
  have hW := integral_beta_weighted_shiftedGenerator ha hb (p.derivative * p.derivative)
  have hprod (x : ℝ) : x * (1 - x) * wfSelectionMutationGenerator 0 (a + 1) (b + 1)
      (fun z => (p.derivative * p.derivative).eval z) x = 2 * U x + H x := by
    rw [wfSelectionMutationGenerator_polynomial_mul]
    dsimp [U, H]
    ring
  simp_rw [hprod] at hW
  rw [integral_add (hUi.const_mul _) hHi, integral_const_mul] at hW
  have hD := integral_wfSelectionMutationGenerator_wrightMeasureSel_dirichlet 0 ha hb r p
  rw [hbeta] at hD
  simp_rw [hr] at hD
  have he (x : ℝ) : x * (1 - x) * r.derivative.eval x * p.derivative.eval x =
      U x - (a + b) / 2 * E x := by
    rw [hrd]
    dsimp [U, E]
    ring
  simp_rw [he] at hD
  rw [integral_sub hUi (hEi.const_mul _), integral_const_mul] at hD
  simp only [← pow_two] at hD
  change (∫ x, (wfSelectionMutationGenerator 0 a b (fun z => p.eval z) x) ^ 2
    ∂ProbabilityTheory.betaMeasure a b) =
    -(1 / 2 : ℝ) * ((∫ x, U x ∂ProbabilityTheory.betaMeasure a b) -
      (a + b) / 2 * ∫ x, E x ∂ProbabilityTheory.betaMeasure a b) at hD
  change 4 * (∫ x, (wfSelectionMutationGenerator 0 a b (fun z => p.eval z) x) ^ 2
    ∂ProbabilityTheory.betaMeasure a b) =
    (a + b) * (∫ x, E x ∂ProbabilityTheory.betaMeasure a b) +
      ∫ x, H x ∂ProbabilityTheory.betaMeasure a b
  linarith

theorem beta_polynomial_poincare
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (p : ℝ[X]) :
    (a + b) * (∫ x,
      (p.eval x - ∫ y, p.eval y ∂ProbabilityTheory.betaMeasure a b) ^ 2
        ∂ProbabilityTheory.betaMeasure a b) ≤
      ∫ x, x * (1 - x) * (p.derivative.eval x) ^ 2
        ∂ProbabilityTheory.betaMeasure a b := by
  have := ProbabilityTheory.isProbabilityMeasureBeta ha hb
  have hbeta : wrightMeasureSel 0 a b = ProbabilityTheory.betaMeasure a b := by
    simp [wrightMeasureSel]
  have hi (f : ℝ → ℝ) (hf : Continuous f) :
      Integrable f (ProbabilityTheory.betaMeasure a b) := by
    have hr : (ProbabilityTheory.betaMeasure a b).restrict (Icc (0 : ℝ) 1) =
        ProbabilityTheory.betaMeasure a b :=
      Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.2 (betaMeasure_Icc_compl a b))
    rw [← hr]
    exact hf.continuousOn.integrableOn_compact isCompact_Icc
  let m : ℝ := ∫ x, p.eval x ∂ProbabilityTheory.betaMeasure a b
  let V : ℝ := ∫ x, (p.eval x - m) ^ 2 ∂ProbabilityTheory.betaMeasure a b
  let θ : ℝ := a + b
  obtain ⟨q, hq⟩ := beta_polynomial_poisson_exists ha hb p
  let U : ℝ → ℝ := fun x => x * (1 - x) * p.derivative.eval x * q.derivative.eval x
  let E : ℝ → ℝ := fun x => x * (1 - x) * (p.derivative.eval x) ^ 2
  let F : ℝ → ℝ := fun x => x * (1 - x) * (q.derivative.eval x) ^ 2
  have hUi : Integrable U (ProbabilityTheory.betaMeasure a b) := hi _ (by dsimp [U]; fun_prop)
  have hEi : Integrable E (ProbabilityTheory.betaMeasure a b) := hi _ (by dsimp [E]; fun_prop)
  have hFi : Integrable F (ProbabilityTheory.betaMeasure a b) := hi _ (by dsimp [F]; fun_prop)
  have hci : Integrable (fun x => p.eval x - m) (ProbabilityTheory.betaMeasure a b) :=
    hi _ (p.continuous.sub continuous_const)
  have hc0 : (∫ x, (p.eval x - m) ∂ProbabilityTheory.betaMeasure a b) = 0 := by
    rw [integral_sub (hi _ p.continuous) (integrable_const m)]
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul, m, sub_self]
  have hL : (∫ x, p.eval x * (p.eval x - m) ∂ProbabilityTheory.betaMeasure a b) = V := by
    have he (x : ℝ) : p.eval x * (p.eval x - m) =
        (p.eval x - m) ^ 2 + m * (p.eval x - m) := by ring
    simp_rw [he]
    rw [integral_add (hi _ (by fun_prop)) (hci.const_mul _), integral_const_mul, hc0]
    simp only [mul_zero, add_zero, V]
  have hcross : (∫ x, U x ∂ProbabilityTheory.betaMeasure a b) = -2 * V := by
    have hd := integral_wfSelectionMutationGenerator_wrightMeasureSel_dirichlet 0 ha hb p q
    rw [hbeta] at hd
    simp_rw [hq] at hd
    change (∫ x, p.eval x * (p.eval x - m) ∂ProbabilityTheory.betaMeasure a b) =
      -(1 / 2 : ℝ) * ∫ x, U x ∂ProbabilityTheory.betaMeasure a b at hd
    rw [hL] at hd
    linarith
  have hB := beta_polynomial_generator_bochner ha hb q
  simp_rw [hq] at hB
  have hH : 0 ≤ ∫ x, (x * (1 - x)) ^ 2 * (q.derivative.derivative.eval x) ^ 2
      ∂ProbabilityTheory.betaMeasure a b :=
    integral_nonneg fun x => mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hbound : θ * (∫ x, F x ∂ProbabilityTheory.betaMeasure a b) ≤ 4 * V := by
    change 4 * V = θ * (∫ x, F x ∂ProbabilityTheory.betaMeasure a b) + _ at hB
    linarith
  have hN : 0 ≤ ∫ x, x * (1 - x) *
      (p.derivative.eval x + θ / 2 * q.derivative.eval x) ^ 2
      ∂ProbabilityTheory.betaMeasure a b := by
    apply integral_nonneg_of_ae
    filter_upwards [mem_ae_iff.2 (betaMeasure_Icc_compl a b)] with x hx
    exact mul_nonneg (mul_nonneg hx.1 (sub_nonneg.mpr hx.2)) (sq_nonneg _)
  have he (x : ℝ) : x * (1 - x) *
      (p.derivative.eval x + θ / 2 * q.derivative.eval x) ^ 2 =
      E x + θ * U x + θ ^ 2 / 4 * F x := by dsimp [E, U, F]; ring
  simp_rw [he] at hN
  rw [integral_add (f := fun x => E x + θ * U x)
    (g := fun x => θ ^ 2 / 4 * F x) (hEi.add (hUi.const_mul _)) (hFi.const_mul _),
    integral_add (f := fun x => E x) (g := fun x => θ * U x) hEi (hUi.const_mul _),
    integral_const_mul, integral_const_mul, hcross] at hN
  have hbound' := mul_le_mul_of_nonneg_left hbound (show 0 ≤ θ / 4 by dsimp [θ]; positivity)
  change θ * V ≤ ∫ x, E x ∂ProbabilityTheory.betaMeasure a b
  nlinarith

theorem beta_polynomial_poincare_affine_eq
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (u v : ℝ) :
    (a + b) * (∫ x,
      ((u * x + v) - ∫ y, (u * y + v) ∂ProbabilityTheory.betaMeasure a b) ^ 2
        ∂ProbabilityTheory.betaMeasure a b) =
      ∫ x, x * (1 - x) * u ^ 2 ∂ProbabilityTheory.betaMeasure a b := by
  have := ProbabilityTheory.isProbabilityMeasureBeta ha hb
  have hi (f : ℝ → ℝ) (hf : Continuous f) :
      Integrable f (ProbabilityTheory.betaMeasure a b) := by
    have hr : (ProbabilityTheory.betaMeasure a b).restrict (Icc (0 : ℝ) 1) =
        ProbabilityTheory.betaMeasure a b :=
      Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.2 (betaMeasure_Icc_compl a b))
    rw [← hr]
    exact hf.continuousOn.integrableOn_compact isCompact_Icc
  have hi1 := hi (fun x : ℝ => x) continuous_id
  have hi2 := hi (fun x : ℝ => x ^ 2) (continuous_id.pow 2)
  let m1 : ℝ := ∫ x, x ∂ProbabilityTheory.betaMeasure a b
  let m2 : ℝ := ∫ x, x ^ 2 ∂ProbabilityTheory.betaMeasure a b
  have hm0 := wfMutation_moment_recurrence a b (betaMeasure_Icc_compl a b)
    (integral_wfSelectionMutationGenerator_betaMeasure ha hb) 0
  have hm1 := wfMutation_moment_recurrence a b (betaMeasure_Icc_compl a b)
    (integral_wfSelectionMutationGenerator_betaMeasure ha hb) 1
  norm_num at hm0 hm1
  change (a + b) * m1 = a at hm0
  change (1 + a + b) * m2 = (1 + a) * m1 at hm1
  have hv : (a + b) * (m2 - m1 ^ 2) = m1 - m2 := by
    have hh := congrArg (fun z : ℝ => z * m1) hm0
    nlinarith
  have hmean : (∫ y, (u * y + v) ∂ProbabilityTheory.betaMeasure a b) = u * m1 + v := by
    rw [integral_add (f := fun y : ℝ => u * y) (g := fun _ => v)
      (hi1.const_mul _) (integrable_const v), integral_const_mul]
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul, m1]
  rw [hmean]
  have hvar : (∫ x, ((u * x + v) - (u * m1 + v)) ^ 2
      ∂ProbabilityTheory.betaMeasure a b) = u ^ 2 * (m2 - m1 ^ 2) := by
    have he (x : ℝ) : ((u * x + v) - (u * m1 + v)) ^ 2 =
        u ^ 2 * x ^ 2 + (-2 * u ^ 2 * m1) * x + u ^ 2 * m1 ^ 2 := by ring
    simp_rw [he]
    rw [integral_add (f := fun x : ℝ => u ^ 2 * x ^ 2 + (-2 * u ^ 2 * m1) * x)
      (g := fun _ => u ^ 2 * m1 ^ 2)
      ((hi2.const_mul _).add (hi1.const_mul _)) (integrable_const _),
      integral_add (f := fun x : ℝ => u ^ 2 * x ^ 2)
        (g := fun x : ℝ => (-2 * u ^ 2 * m1) * x) (hi2.const_mul _) (hi1.const_mul _),
      integral_const_mul, integral_const_mul]
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
    change u ^ 2 * m2 + (-2 * u ^ 2 * m1) * m1 + u ^ 2 * m1 ^ 2 = _
    ring
  have henergy : (∫ x, x * (1 - x) * u ^ 2 ∂ProbabilityTheory.betaMeasure a b) =
      u ^ 2 * (m1 - m2) := by
    have he (x : ℝ) : x * (1 - x) * u ^ 2 = u ^ 2 * x - u ^ 2 * x ^ 2 := by ring
    simp_rw [he]
    rw [integral_sub (f := fun x : ℝ => u ^ 2 * x)
      (g := fun x : ℝ => u ^ 2 * x ^ 2) (hi1.const_mul _) (hi2.const_mul _),
      integral_const_mul, integral_const_mul]
    change u ^ 2 * m1 - u ^ 2 * m2 = _
    ring
  rw [hvar, henergy]
  calc (a + b) * (u ^ 2 * (m2 - m1 ^ 2)) =
      u ^ 2 * ((a + b) * (m2 - m1 ^ 2)) := by ring
    _ = u ^ 2 * (m1 - m2) := by rw [hv]

theorem beta_polynomial_poincare_optimal
    {a b c : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hc : ∀ p : ℝ[X], c * (∫ x,
      (p.eval x - ∫ y, p.eval y ∂ProbabilityTheory.betaMeasure a b) ^ 2
        ∂ProbabilityTheory.betaMeasure a b) ≤
      ∫ x, x * (1 - x) * (p.derivative.eval x) ^ 2
        ∂ProbabilityTheory.betaMeasure a b) : c ≤ a + b := by
  have := ProbabilityTheory.isProbabilityMeasureBeta ha hb
  have hbeta : wrightMeasureSel 0 a b = ProbabilityTheory.betaMeasure a b := by
    simp [wrightMeasureSel]
  let V : ℝ := ∫ x, (x - ∫ y, y ∂ProbabilityTheory.betaMeasure a b) ^ 2
    ∂ProbabilityTheory.betaMeasure a b
  have hF := beta_polynomial_poincare_affine_eq ha hb 1 0
  simp only [one_mul, add_zero, one_pow, mul_one] at hF
  change (a + b) * V = ∫ x, x * (1 - x) ∂ProbabilityTheory.betaMeasure a b at hF
  have hVn : 0 ≤ V := integral_nonneg fun x => sq_nonneg _
  have hVne : V ≠ 0 := by
    intro hzero
    have hE : (∫ x, x * (1 - x) ∂ProbabilityTheory.betaMeasure a b) = 0 := by
      rw [← hF, hzero, mul_zero]
    have hD := integral_wfSelectionMutationGenerator_wrightMeasureSel_dirichlet 0 ha hb X X
    rw [hbeta] at hD
    simp only [eval_X, derivative_X, eval_one, mul_one] at hD
    rw [hE, mul_zero] at hD
    have hZ := (integral_wfSelectionMutationGenerator_wrightMeasureSel_eq_zero_iff
      0 ha hb X).mp (by rw [hbeta]; simpa only [eval_X] using hD)
    have he := congrArg (fun r : ℝ[X] => r.coeff 1) hZ
    norm_num at he
  have hVp : 0 < V := lt_of_le_of_ne hVn (Ne.symm hVne)
  have hX := hc X
  simp only [eval_X, derivative_X, eval_one, one_pow, mul_one] at hX
  change c * V ≤ ∫ x, x * (1 - x) ∂ProbabilityTheory.betaMeasure a b at hX
  rw [← hF] at hX
  exact (mul_le_mul_iff_left₀ hVp).mp hX

theorem beta_polynomial_generator_spectral_gap
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (p : ℝ[X]) :
    (a + b) / 2 * (∫ x,
      (p.eval x - ∫ y, p.eval y ∂ProbabilityTheory.betaMeasure a b) ^ 2
        ∂ProbabilityTheory.betaMeasure a b) ≤
      -(∫ x, p.eval x * wfSelectionMutationGenerator 0 a b
        (fun z => p.eval z) x ∂ProbabilityTheory.betaMeasure a b) := by
  have := ProbabilityTheory.isProbabilityMeasureBeta ha hb
  have hbeta : wrightMeasureSel 0 a b = ProbabilityTheory.betaMeasure a b := by
    simp [wrightMeasureSel]
  have hP := beta_polynomial_poincare ha hb p
  have hD := integral_wfSelectionMutationGenerator_wrightMeasureSel_dirichlet 0 ha hb p p
  rw [hbeta] at hD
  simp only [pow_two, mul_assoc] at hP hD ⊢
  nlinarith

end Rhone.Diffusion
