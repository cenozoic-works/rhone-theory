/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/


module

public import Rhone.Diffusion.WrightFisher.Mutation.PolynomialSpectrum
public import Rhone.Diffusion.WrightFisher.PolynomialEigenfunctionRegression
public import Rhone.Diffusion.WrightFisher.Mutation.Covariance
public import Mathlib.Algebra.Polynomial.Sequence
public import Mathlib.LinearAlgebra.BilinearMap
public import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction

/-!
# Neutral stationary polynomial two-time balance -/

@[expose] public section

namespace Rhone.Diffusion

open MeasureTheory Polynomial Set Probability Module
open scoped NNReal BoundedContinuousFunction

theorem IsWrightFisherSelectionMutationInitialLaw.mutation_polynomial_two_time_balance
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {mu0 : Measure ℝ} {P : Measure C(ℝ≥0, ℝ)}
    (hP : IsWrightFisherSelectionMutationInitialLaw 0 a b mu0 P)
    (hstat : ∀ u : ℝ≥0,
      P.map (fun w => w u) = ProbabilityTheory.betaMeasure a b)
    (p q : ℝ[X]) (s t : ℝ≥0) (hst : s ≤ t) :
    (∫ w, p.eval (w s) * q.eval (w t) ∂P) =
      ∫ w, q.eval (w s) * p.eval (w t) ∂P := by
  classical
  have := hP.1
  let clamp : C(ℝ, Icc (0 : ℝ) 1) :=
    ⟨fun x => ⟨clampUnit x, clampUnit_mem x⟩, continuous_clampUnit.subtype_mk _⟩
  let H (f : ℝ[X]) : ℝ →ᵇ ℝ :=
    (BoundedContinuousFunction.mkOfCompact
      ⟨fun x : Icc (0 : ℝ) 1 => f.eval (x : ℝ),
        f.continuous.comp continuous_subtype_val⟩).compContinuous clamp
  have hH (f : ℝ[X]) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : H f x = f.eval x := by
    change f.eval (clampUnit x) = f.eval x
    rw [clampUnit_of_mem hx]
  have hi (f g : ℝ[X]) (u v : ℝ≥0) :
      Integrable (fun w : C(ℝ≥0, ℝ) => f.eval (w u) * g.eval (w v)) P := by
    let fB := (H f).compContinuous
      ⟨fun w : C(ℝ≥0, ℝ) => w u, continuous_eval_const u⟩
    let gB := (H g).compContinuous
      ⟨fun w : C(ℝ≥0, ℝ) => w v, continuous_eval_const v⟩
    refine (BoundedContinuousFunction.integrable P (fB * gB)).congr ?_
    filter_upwards [hP.2.2.1] with w hw
    change H f (w u) * H g (w v) = _
    rw [hH f (hw u), hH g (hw v)]
  let F : ℝ[X] →ₗ[ℝ] ℝ[X] →ₗ[ℝ] ℝ :=
    LinearMap.mk₂ ℝ
      (fun f g => ∫ w, f.eval (w s) * g.eval (w t) ∂P)
      (by
        intro f g h
        simp only [eval_add, add_mul]
        exact integral_add (f := fun w : C(ℝ≥0, ℝ) => f.eval (w s) * h.eval (w t))
          (g := fun w : C(ℝ≥0, ℝ) => g.eval (w s) * h.eval (w t)) (hi f h s t) (hi g h s t))
      (by
        intro c f g
        simp only [eval_smul, smul_eq_mul, mul_assoc]
        exact integral_const_mul c _)
      (by
        intro f g h
        simp only [eval_add, mul_add]
        exact integral_add (f := fun w : C(ℝ≥0, ℝ) => f.eval (w s) * g.eval (w t))
          (g := fun w : C(ℝ≥0, ℝ) => f.eval (w s) * h.eval (w t)) (hi f g s t) (hi f h s t))
      (by
        intro c f g
        simp only [eval_smul, smul_eq_mul]
        simp_rw [show ∀ w : C(ℝ≥0, ℝ), f.eval (w s) * (c * g.eval (w t)) =
          c * (f.eval (w s) * g.eval (w t)) by intro w; ring]
        exact integral_const_mul c _)
  have hab : 0 < a + b := add_pos ha hb
  choose E hEm hEd hEA using fun n : ℕ =>
    wfMutationPolynomialGenerator_monic_eigenpolynomial_exists hab n
  let S : Polynomial.Sequence ℝ :=
    { elems' := E
      degree_eq' := fun n => by rw [degree_eq_natDegree (hEm n).ne_zero, hEd n] }
  have hCoeff (n : ℕ) : IsUnit (E n).leadingCoeff := by
    rw [(hEm n).leadingCoeff]
    exact isUnit_one
  let B : Basis ℕ ℝ ℝ[X] := S.basis hCoeff
  have hBe (n : ℕ) : B n = E n := S.basis_eq_self hCoeff n
  let lam (n : ℕ) : ℝ := (n : ℝ) * ((n : ℝ) - 1 + a + b) / 2
  have hReg (f g : ℝ[X]) (rate : ℝ)
      (hg : wfMutationPolynomialGenerator a b g = -C rate * g) :
      (∫ w, f.eval (w s) * g.eval (w t) ∂P) =
        Real.exp (-rate * ((t : ℝ) - s)) *
          (∫ x, f.eval x * g.eval x ∂ProbabilityTheory.betaMeasure a b) := by
    let h : (Fin 1 → ℝ) →ᵇ ℝ := (H f).compContinuous
      ⟨fun v : Fin 1 → ℝ => v 0, continuous_apply 0⟩
    have hge (x : ℝ) (_hx : x ∈ Icc (0 : ℝ) 1) :
        wfSelectionMutationGenerator 0 a b (fun y => g.eval y) x = -rate * g.eval x := by
      rw [← wfMutationPolynomialGenerator_eval, hg]
      simp only [eval_mul, eval_neg, eval_C]
    have her := hP.polynomial_eigenfunction_regression g hge s t hst 1
      (fun _ => s) (fun _ => le_rfl) h
    have hleft : (∫ w, g.eval (w t) * h (fun _ : Fin 1 => w s) ∂P) =
        ∫ w, f.eval (w s) * g.eval (w t) ∂P := by
      apply integral_congr_ae
      filter_upwards [hP.2.2.1] with w hw
      change g.eval (w t) * H f (w s) = _
      rw [hH f (hw s)]
      ring
    have hright : (∫ w, g.eval (w s) * h (fun _ : Fin 1 => w s) ∂P) =
        ∫ x, f.eval x * g.eval x ∂ProbabilityTheory.betaMeasure a b := by
      calc _ = ∫ w, f.eval (w s) * g.eval (w s) ∂P := by
            apply integral_congr_ae
            filter_upwards [hP.2.2.1] with w hw
            change g.eval (w s) * H f (w s) = _
            rw [hH f (hw s)]
            ring
           _ = _ := by
            rw [← hstat s]
            exact (integral_map (f := fun x : ℝ => f.eval x * g.eval x)
              (continuous_eval_const s).aemeasurable
              (f.continuous.mul g.continuous).aestronglyMeasurable).symm
    rw [hleft, hright] at her
    exact her
  have hpair (i j : ℕ) : F (E i) (E j) = F (E j) (E i) := by
    change (∫ w, (E i).eval (w s) * (E j).eval (w t) ∂P) =
      ∫ w, (E j).eval (w s) * (E i).eval (w t) ∂P
    rw [hReg (E i) (E j) (lam j) (hEA j), hReg (E j) (E i) (lam i) (hEA i)]
    have hcomm : (∫ x, (E j).eval x * (E i).eval x
        ∂ProbabilityTheory.betaMeasure a b) =
        ∫ x, (E i).eval x * (E j).eval x ∂ProbabilityTheory.betaMeasure a b :=
      integral_congr_ae (Filter.Eventually.of_forall fun x => mul_comm _ _)
    rw [hcomm]
    by_cases hij : lam i = lam j
    · rw [hij]
    · have hz := wfMutationPolynomialGenerator_eigenpolynomials_orthogonal ha hb hij
        (E i) (E j) (hEA i) (hEA j)
      rw [hz]
      simp only [mul_zero]
  have hF : F = F.flip := by
    apply B.ext
    intro i
    apply B.ext
    intro j
    change F (B i) (B j) = F (B j) (B i)
    simpa only [hBe] using hpair i j
  exact congrArg (fun A : ℝ[X] →ₗ[ℝ] ℝ[X] →ₗ[ℝ] ℝ => A p q) hF

theorem wrightFisherMutation_stationaryPolynomialBalanceLaw_exists
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∃ P : Measure C(ℝ≥0, ℝ),
      IsWrightFisherSelectionMutationInitialLaw 0 a b
        (ProbabilityTheory.betaMeasure a b) P ∧
      (∀ u : ℝ≥0, P.map (fun w => w u) = ProbabilityTheory.betaMeasure a b) ∧
      (∀ u : ℝ≥0, P.map (wfSMShiftPath u) = P) ∧
      ∀ (p q : ℝ[X]) (s t : ℝ≥0), s ≤ t →
        (∫ w, p.eval (w s) * q.eval (w t) ∂P) =
          ∫ w, q.eval (w s) * p.eval (w t) ∂P := by
  obtain ⟨P, hP, hstat, hshift, _⟩ := wrightFisherMutation_stationaryCovarianceLaw_exists ha hb
  refine ⟨P, hP, hstat, hshift, ?_⟩
  intro p q s t hst
  exact hP.mutation_polynomial_two_time_balance ha hb hstat p q s t hst

end Rhone.Diffusion
