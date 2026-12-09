/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Rhone.Diffusion.TwoLocus.SelectedConditioning
public import Rhone.Diffusion.Hitchhiking.RecombinationLeakage
public import Rhone.Diffusion.TwoLocus.MarginalGenerator
public import Rhone.Diffusion.WrightFisher.Selection.ConditioningSignSymmetry
public import Mathlib.Analysis.Calculus.ContDiff.Polynomial
public import Mathlib.Topology.ContinuousMap.Weierstrass

/-!
# Exponential tilt of full two-locus polynomial cylinders -/

@[expose] public section

namespace Rhone.Diffusion

open MeasureTheory MvPolynomial Polynomial Filter Topology Set
open scoped NNReal ENNReal BoundedContinuousFunction

theorem twoLocus_exponential_polynomial_cylinder_identity
    {KA KB : ℕ} {sigma rho : ℝ}
    {piA : Fin KA → ℝ} {piB : Fin KB → ℝ}
    {i0 : Fin KA}
    {P : Measure C(ℝ≥0, Fin KA × Fin KB → ℝ)}
    (hP : IsProbabilityMeasure P ∧
      (∀ᵐ w ∂P, ∀ t : ℝ≥0, w t ∈ gameteSimplex KA KB) ∧
      (∀ f : MvPolynomial (Fin KA × Fin KB) ℝ,
        ∀ s t : ℝ≥0, s ≤ t →
        ∀ (k : ℕ) (r : Fin k → ℝ≥0), (∀ j, r j ≤ s) →
        ∀ h : (Fin k → Fin KA × Fin KB → ℝ) →ᵇ ℝ,
          (∫ w, (MvPolynomial.eval (w t) f - MvPolynomial.eval (w s) f -
            ∫ u in (s : ℝ)..t, MvPolynomial.eval (w u.toNNReal)
              (twoLocusGenerator 0 0 rho piA piB i0 sigma f)) *
              h (fun j => w (r j)) ∂P) = 0))
    (f : MvPolynomial (Fin KA × Fin KB) ℝ)
    (s t : ℝ≥0) (hst : s ≤ t)
    (k : ℕ) (r : Fin k → ℝ≥0) (hr : ∀ j, r j ≤ s)
    (h : (Fin k → Fin KA × Fin KB → ℝ) →ᵇ ℝ) :
    let Y : (Fin KA × Fin KB → ℝ) → ℝ :=
      fun z => MvPolynomial.eval z (margA (KB := KB) i0)
    (∫ w, (Real.exp (-sigma * Y (w t)) * MvPolynomial.eval (w t) f -
        Real.exp (-sigma * Y (w s)) * MvPolynomial.eval (w s) f -
        ∫ u in (s : ℝ)..t,
          Real.exp (-sigma * Y (w u.toNNReal)) *
            MvPolynomial.eval (w u.toNNReal)
              (twoLocusGenerator 0 0 rho piA piB i0 (-sigma) f)) *
        h (fun j => w (r j)) ∂P) = 0 := by
  classical
  let G := Fin KA × Fin KB
  let E := C(ℝ≥0, G → ℝ)
  let Y : (G → ℝ) → ℝ := fun z => MvPolynomial.eval z (margA (KB := KB) i0)
  let V : (G → ℝ) → ℝ := fun z => MvPolynomial.eval z f
  let D : (G → ℝ) → ℝ := fun z => MvPolynomial.eval z (selDrift i0 f)
  have : IsProbabilityMeasure P := hP.1
  have hYc : Continuous Y := MvPolynomial.continuous_eval _
  have hVc : Continuous V := MvPolynomial.continuous_eval _
  have hDc : Continuous D := MvPolynomial.continuous_eval _
  have hgeom {z : G → ℝ} (hz : z ∈ gameteSimplex KA KB) :
      Y z ∈ Icc (0 : ℝ) 1 := by
    have hy : Y z = ∑ j, z (i0,j) := by simp [Y, margA]
    have hy0 : 0 ≤ Y z := by rw [hy]; exact Finset.sum_nonneg fun j _ => hz.1 _
    refine ⟨hy0, ?_⟩
    rw [hy]
    calc
      _ ≤ ∑ i, ∑ j, z (i,j) := Finset.single_le_sum
        (fun i _ => Finset.sum_nonneg fun j _ => hz.1 _) (Finset.mem_univ i0)
      _ = 1 := by simpa only [Fintype.sum_prod_type] using hz.2
  have hNE : Nonempty (Fin KB) := by
    by_contra hn
    have : IsEmpty (Fin KB) := not_nonempty_iff.mp hn
    obtain ⟨w, hw⟩ := hP.2.1.exists
    have hz := (hw 0).2
    simp at hz
  let j0 : Fin KB := Classical.choice hNE
  let e (p : ℝ[X]) : MvPolynomial G ℝ := p.eval₂ MvPolynomial.C (margA (KB := KB) i0)
  have heval (p : ℝ[X]) (z : G → ℝ) : MvPolynomial.eval z (e p) = p.eval (Y z) := by
    simp [e, Y, Polynomial.eval₂_eq_sum, Polynomial.eval_eq_sum, Polynomial.sum]
  have hchain (D : Derivation ℝ (MvPolynomial G ℝ) (MvPolynomial G ℝ)) (p : ℝ[X]) :
      D (e p) = e p.derivative * D (margA (KB := KB) i0) := by
    simpa only [e, Polynomial.aeval_def, smul_eq_mul, MvPolynomial.algebraMap_eq]
      using D.map_aeval p (margA (KB := KB) i0)
  have hpart (k : G) (p : ℝ[X]) :
      pderiv k (e p) = if k.1 = i0 then e p.derivative else 0 := by
    rw [hchain, pderiv_margA]
    split_ifs <;> simp
  have hprod (z : G → ℝ) (f q : MvPolynomial G ℝ) :
      MvPolynomial.eval z (twoLocusGenerator 0 0 rho piA piB i0 sigma (f*q)) =
        MvPolynomial.eval z (twoLocusGenerator 0 0 rho piA piB i0 sigma f) *
          MvPolynomial.eval z q +
        MvPolynomial.eval z f *
          MvPolynomial.eval z (twoLocusGenerator 0 0 rho piA piB i0 sigma q) +
        ∑ i, ∑ j, z i * ((if i=j then 1 else 0)-z j) *
          (MvPolynomial.eval z (pderiv i f) * MvPolynomial.eval z (pderiv j q) +
            MvPolynomial.eval z (pderiv j f) * MvPolynomial.eval z (pderiv i q)) := by
    let a (i j : G) := z i * ((if i=j then 1 else 0)-z j)
    have h2 (i j : G) : a i j * MvPolynomial.eval z (pderiv i (pderiv j (f*q))) =
        (a i j * MvPolynomial.eval z (pderiv i (pderiv j f))) * MvPolynomial.eval z q +
        MvPolynomial.eval z f * (a i j * MvPolynomial.eval z (pderiv i (pderiv j q))) +
        a i j * (MvPolynomial.eval z (pderiv i f) * MvPolynomial.eval z (pderiv j q) +
          MvPolynomial.eval z (pderiv j f) * MvPolynomial.eval z (pderiv i q)) := by
      simp only [MvPolynomial.pderiv_mul, map_add, map_mul]
      ring
    have h1 (i : G) : MvPolynomial.eval z (neutralDrift 0 0 rho piA piB i) *
        MvPolynomial.eval z (pderiv i (f*q)) =
        (MvPolynomial.eval z (neutralDrift 0 0 rho piA piB i) *
          MvPolynomial.eval z (pderiv i f)) * MvPolynomial.eval z q +
        MvPolynomial.eval z f * (MvPolynomial.eval z (neutralDrift 0 0 rho piA piB i) *
          MvPolynomial.eval z (pderiv i q)) := by
      simp only [MvPolynomial.pderiv_mul, map_add, map_mul]
      ring
    simp only [twoLocusGenerator, neutralGenerator, map_add, map_sum, map_mul,
      MvPolynomial.eval_X, MvPolynomial.eval_C, map_sub]
    change ((∑ i, ∑ j, a i j * MvPolynomial.eval z (pderiv i (pderiv j (f*q)))) +
      ∑ i, MvPolynomial.eval z (neutralDrift 0 0 rho piA piB i) *
        MvPolynomial.eval z (pderiv i (f*q))) +
      sigma * MvPolynomial.eval z (selDrift i0 (f*q)) = _
    simp_rw [h2, h1, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
    rw [Derivation.leibniz]
    simp only [map_add, smul_eq_mul, map_mul]
    dsimp only [a]
    ring
  have hrow (z : G → ℝ) (i : G) :
      (∑ j : G, z i * ((if i=j then 1 else 0)-z j) *
        (if j.1=i0 then 1 else 0)) =
        z i * ((if i.1=i0 then 1 else 0)-Y z) := by
    have hy : (∑ j : G, z j * (if j.1=i0 then 1 else 0)) = Y z := by
      dsimp only [G] at *
      rw [Fintype.sum_prod_type]
      simp [Y, margA, mul_ite, Finset.sum_ite_irrel]
    have he : (∑ j : G, (if i=j then (1 : ℝ) else 0) *
        (if j.1=i0 then 1 else 0)) = (if i.1=i0 then 1 else 0) := by
      simp only [ite_mul, one_mul, zero_mul]
      exact Fintype.sum_ite_eq i (fun j : G => if j.1=i0 then (1 : ℝ) else 0)
    calc
      _ = ∑ j : G, z i * ((if i=j then 1 else 0) *
          (if j.1=i0 then 1 else 0) - z j * (if j.1=i0 then 1 else 0)) := by
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ = z i * ((∑ j : G, (if i=j then 1 else 0) *
          (if j.1=i0 then 1 else 0)) - ∑ j : G, z j * (if j.1=i0 then 1 else 0)) := by
        rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      _ = _ := by rw [he, hy]
  have hDsum (z : G → ℝ) : D z =
      ∑ i : G, z i * ((if i.1=i0 then 1 else 0)-Y z) *
        MvPolynomial.eval z (pderiv i f) := by
    dsimp only [D]
    rw [selDrift_eq_sum]
    simp only [map_sum, map_mul, map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C]
    rfl
  have hcross (z : G → ℝ) (p : ℝ[X]) :
      (∑ i, ∑ j, z i * ((if i=j then 1 else 0)-z j) *
        (MvPolynomial.eval z (pderiv i f) * MvPolynomial.eval z (pderiv j (e p)) +
          MvPolynomial.eval z (pderiv j f) * MvPolynomial.eval z (pderiv i (e p)))) =
        2 * D z * p.derivative.eval (Y z) := by
    let cov (i j : G) := z i * ((if i=j then 1 else 0)-z j)
    let df (i : G) := MvPolynomial.eval z (pderiv i f)
    let B (i : G) : ℝ := if i.1=i0 then 1 else 0
    have has (i j : G) : cov i j = cov j i := by
      dsimp [cov]
      by_cases he : i=j
      · subst j; rfl
      · simp only [he, Ne.symm he, ite_false, zero_sub]
        ring
    have hp (i : G) : MvPolynomial.eval z (pderiv i (e p)) =
        B i * p.derivative.eval (Y z) := by
      rw [hpart]
      dsimp [B]
      split_ifs <;> simp [heval]
    have hone : (∑ i, ∑ j, cov i j * (df i * B j)) = D z := by
      calc
        _ = ∑ i, df i * ∑ j, cov i j * B j := by
          apply Finset.sum_congr rfl
          intro i _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j _
          ring
        _ = ∑ i, df i * (z i * ((if i.1=i0 then 1 else 0)-Y z)) := by
          simp only [cov, B, hrow]
        _ = D z := by
          rw [hDsum]
          apply Finset.sum_congr rfl
          intro i _
          dsimp only [df]
          ring
    have htwo : (∑ i, ∑ j, cov i j * (df j * B i)) = D z := by
      rw [Finset.sum_comm]
      simpa only [has] using hone
    simp_rw [hp]
    calc
      _ = ((∑ i, ∑ j, cov i j * (df i * B j)) +
          ∑ i, ∑ j, cov i j * (df j * B i)) * p.derivative.eval (Y z) := by
        rw [add_mul]
        simp only [Finset.sum_mul]
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro j _
        dsimp only [cov, df]
        ring
      _ = _ := by rw [hone, htwo]; ring
  have hpgen (z : G → ℝ) (hz : z ∈ gameteSimplex KA KB) (p : ℝ[X]) :
      MvPolynomial.eval z (twoLocusGenerator 0 0 rho piA piB i0 sigma (e p)) =
        Y z * (1-Y z) * p.derivative.derivative.eval (Y z) +
          sigma * Y z * (1-Y z) * p.derivative.eval (Y z) := by
    let pb : Fin KB → ℝ := fun j => if j=j0 then 1 else 0
    have hpb : ∑ j, pb j = 1 := by simp [pb]
    have he := twoLocusGenerator_favoredMarginal_half 0 0 rho piA hpb i0 sigma hz.2 p
    have hpi : twoLocusGenerator 0 0 rho piA pb i0 sigma (e p) =
        twoLocusGenerator 0 0 rho piA piB i0 sigma (e p) := by
      simp [twoLocusGenerator, neutralGenerator, neutralDrift]
    change MvPolynomial.eval z (twoLocusGenerator 0 0 rho piA pb i0 sigma (e p)) / 2 =
      wfSelectionMutationGenerator (sigma/2) (0* piA i0) (0*(1-piA i0))
        (fun y => p.eval y) (Y z) at he
    rw [hpi, wfSelectionMutationGenerator, wfGenerator_eval] at he
    simp only [zero_mul, sub_zero, zero_div, add_zero, Polynomial.deriv] at he
    linear_combination 2 * he
  let c0 (z : G → ℝ) := MvPolynomial.eval z
    (twoLocusGenerator 0 0 rho piA piB i0 sigma f)
  let c1 (z : G → ℝ) := sigma*Y z*(1-Y z)*V z + 2*D z
  let c2 (z : G → ℝ) := Y z*(1-Y z)*V z
  let A (v : ℝ → ℝ) (z : G → ℝ) :=
    c0 z * v (Y z) + c1 z * deriv v (Y z) + c2 z * deriv (deriv v) (Y z)
  let F (v : ℝ → ℝ) (z : G → ℝ) := V z * v (Y z)
  have hpoly (z : G → ℝ) (hz : z ∈ gameteSimplex KA KB) (p : ℝ[X]) :
      MvPolynomial.eval z (twoLocusGenerator 0 0 rho piA piB i0 sigma
        (f * e p)) = A (fun y => p.eval y) z := by
    rw [hprod, heval, hpgen z hz p, hcross]
    have hdv : deriv (fun y => p.eval y) = fun y => p.derivative.eval y :=
      funext fun y => p.deriv
    dsimp only [A, c0, c1, c2, V]
    rw [hdv]
    simp only [Polynomial.deriv]
    ring
  have happrox (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f) : ∀ ε : ℝ, 0 < ε → ∃ p : ℝ[X],
      (∀ z ∈ Icc (0 : ℝ) 1, |p.eval z - f z| ≤ ε) ∧
      (∀ z ∈ Icc (0 : ℝ) 1, |p.derivative.eval z - deriv f z| ≤ ε) ∧
      (∀ z ∈ Icc (0 : ℝ) 1, |p.derivative.derivative.eval z - deriv (deriv f) z| ≤ ε) := by
    have hfd : Differentiable ℝ f := hf.differentiable (by norm_num)
    have hf1 : ContDiff ℝ 1 (deriv f) := hf.deriv' (n := 1)
    have hf1c := hf1.continuous
    have hf1d : Differentiable ℝ (deriv f) := hf1.differentiable (by norm_num)
    have hf2c := continuous_deriv_deriv_of_contDiff_two hf
    have herror : ∀ (δ : ℝ), 0 ≤ δ → ∀ (v v' : ℝ → ℝ),
        (∀ z, HasDerivAt v (v' z) z) → Continuous v' → v 0 = 0 →
        (∀ z ∈ Icc (0 : ℝ) 1, |v' z| ≤ δ) → ∀ z ∈ Icc (0 : ℝ) 1, |v z| ≤ δ := by
      intro δ hδ v v' hd hc hz hb z hzi
      have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (a := (0 : ℝ)) (b := z) (fun u _ => hd u) (hc.intervalIntegrable _ _)
      have hn := intervalIntegral.norm_integral_le_of_norm_le_const
        (a := (0 : ℝ)) (b := z) (f := v') (C := δ) (fun u hu =>
          hb u ⟨(uIoc_of_le hzi.1 ▸ hu).1.le, (uIoc_of_le hzi.1 ▸ hu).2.trans hzi.2⟩)
      rw [he, hz, sub_zero, Real.norm_eq_abs, sub_zero, abs_of_nonneg hzi.1] at hn
      exact hn.trans (mul_le_of_le_one_right hδ hzi.2)
    have happrox : ∀ ε : ℝ, 0 < ε → ∃ p : ℝ[X],
        (∀ z ∈ Icc (0 : ℝ) 1, |p.eval z - f z| ≤ ε) ∧
        (∀ z ∈ Icc (0 : ℝ) 1, |p.derivative.eval z - deriv f z| ≤ ε) ∧
        (∀ z ∈ Icc (0 : ℝ) 1, |p.derivative.derivative.eval z - deriv (deriv f) z| ≤ ε) := by
      intro ε hε
      obtain ⟨q, hq⟩ := exists_polynomial_near_of_continuousOn 0 1
        (deriv (deriv f)) hf2c.continuousOn ε hε
      let p : ℝ[X] := Polynomial.C (f 0) + Polynomial.C (deriv f 0) * Polynomial.X +
        ∑ j ∈ Finset.range (q.natDegree + 1),
          Polynomial.C (q.coeff j / (((j : ℝ) + 1) * ((j : ℝ) + 2))) * Polynomial.X ^ (j + 2)
      have hp2 : p.derivative.derivative = q := by
        dsimp [p]
        simp only [derivative_add, derivative_C, derivative_C_mul_X,
          zero_add, derivative_sum, derivative_C_mul_X_pow]
        conv_rhs => rw [q.as_sum_range_C_mul_X_pow]
        apply Finset.sum_congr rfl
        intro j hj
        have h1 : (j : ℝ) + 1 ≠ 0 := by positivity
        have h2 : (j : ℝ) + 2 ≠ 0 := by positivity
        simp only [Nat.cast_add, Nat.cast_ofNat]
        congr 2
        field_simp
        simp [Nat.cast_add]
      have hp0 : p.eval 0 = f 0 := by simp [p, eval_finsetSum, pow_succ]
      have hp1 : p.derivative.eval 0 = deriv f 0 := by
        simp [p, eval_finsetSum, pow_succ]
      have hb2 : ∀ z ∈ Icc (0 : ℝ) 1,
          |p.derivative.derivative.eval z - deriv (deriv f) z| ≤ ε := by
        simpa only [hp2] using fun z hz => (hq z hz).le
      have hb1 : ∀ z ∈ Icc (0 : ℝ) 1,
          |p.derivative.eval z - deriv f z| ≤ ε := by
        apply herror ε hε.le (fun z => p.derivative.eval z - deriv f z)
          (fun z => p.derivative.derivative.eval z - deriv (deriv f) z)
        · intro z
          exact (p.derivative.hasDerivAt z).sub (hf1d z).hasDerivAt
        · exact p.derivative.derivative.continuous.sub hf2c
        · exact sub_eq_zero.mpr hp1
        · exact hb2
      refine ⟨p, ?_, hb1, hb2⟩
      apply herror ε hε.le (fun z => p.eval z - f z)
        (fun z => p.derivative.eval z - deriv f z)
      · intro z
        exact (p.hasDerivAt z).sub (hfd z).hasDerivAt
      · exact p.derivative.continuous.sub hf1c
      · exact sub_eq_zero.mpr hp0
      · exact hb1
    exact happrox
  have hFc (v : ℝ → ℝ) (hv : Continuous v) : Continuous (F v) :=
    hVc.mul (hv.comp hYc)
  have hAc (v : ℝ → ℝ) (hv : ContDiff ℝ 2 v) : Continuous (A v) := by
    have hv0 := hv.continuous
    have hv1 : Continuous (deriv v) := (hv.deriv' (n := 1)).continuous
    have hv2 := continuous_deriv_deriv_of_contDiff_two hv
    have hc0 : Continuous c0 := MvPolynomial.continuous_eval _
    dsimp only [A, c1, c2]
    fun_prop
  have hmix (v : ℝ → ℝ) (hv : ContDiff ℝ 2 v) :
      ∀ s t : ℝ≥0, s ≤ t → ∀ (k : ℕ) (r : Fin k → ℝ≥0), (∀ j, r j ≤ s) →
      ∀ H : (Fin k → G → ℝ) →ᵇ ℝ,
      Integrable (fun w : E => (F v (w t)-F v (w s)-
        ∫ u in (s : ℝ)..t,A v (w u.toNNReal))*H (fun j => w (r j))) P ∧
      (∫ w : E, (F v (w t) - F v (w s) -
        ∫ u in (s : ℝ)..t, A v (w u.toNNReal)) * H (fun j => w (r j)) ∂P) = 0 := by
    intro s t hst k r hr H
    let HH : E → ℝ := fun w => H (fun j => w (r j))
    let defect (v : ℝ → ℝ) (w : E) :=
      (F v (w t) - F v (w s) - ∫ u in (s : ℝ)..t, A v (w u.toNNReal)) * HH w
    have hHHc : Continuous HH := H.continuous.comp
      (continuous_pi fun j => continuous_eval_const _)
    have hHHb : ∀ w, ‖HH w‖ ≤ ‖H‖ := fun w => H.norm_coe_le_norm _
    have hdefI (q : ℝ → ℝ) (hq : ContDiff ℝ 2 q) : Integrable (defect q) P := by
      obtain ⟨B, hB⟩ := (isCompact_gameteSimplex (KA := KA) (KB := KB)).exists_bound_of_continuousOn
        (hFc q hq.continuous).continuousOn
      obtain ⟨D, hD⟩ := (isCompact_gameteSimplex (KA := KA) (KB := KB)).exists_bound_of_continuousOn
        (hAc q hq).continuousOn
      have hgi (u : ℝ≥0) : Integrable (fun w : E => F q (w u)) P := by
        apply Integrable.of_bound
          ((hFc q hq.continuous).comp
            (continuous_eval_const u)).aestronglyMeasurable |B|
        filter_upwards [hP.2.1] with w hw
        exact (hB _ (hw u)).trans (le_abs_self B)
      have hJc : Continuous (fun w : E => ∫ u in (s : ℝ)..t, A q (w u.toNNReal)) :=
        intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
          (f := fun (w : E) (u : ℝ) => A q (w u.toNNReal))
          ((hAc q hq).comp (continuous_eval.comp
            (continuous_fst.prodMk (continuous_real_toNNReal.comp continuous_snd)))) _ _
      have hJi : Integrable (fun w : E => ∫ u in (s : ℝ)..t, A q (w u.toNNReal)) P := by
        apply Integrable.of_bound hJc.aestronglyMeasurable (|D| * |(t : ℝ)-s|)
        filter_upwards [hP.2.1] with w hw
        exact intervalIntegral.norm_integral_le_of_norm_le_const fun u _ =>
          (hD _ (hw _)).trans (le_abs_self D)
      exact ((hgi t).sub (hgi s) |>.sub hJi).mul_bdd hHHc.aestronglyMeasurable
        (ae_of_all _ hHHb)
    refine ⟨hdefI v hv, ?_⟩
    obtain ⟨B, hB⟩ := (isCompact_gameteSimplex (KA := KA) (KB := KB)).exists_bound_of_continuousOn
      hVc.continuousOn
    let W (z : G → ℝ) := |c0 z| + |c1 z| + |c2 z|
    have hWc : Continuous W := by
      have hc0 : Continuous c0 := MvPolynomial.continuous_eval _
      dsimp [W, c1, c2]
      fun_prop
    obtain ⟨C, hC⟩ := (isCompact_gameteSimplex (KA := KA) (KB := KB)).exists_bound_of_continuousOn
      hWc.continuousOn
    have hWb {z : G → ℝ} (hz : z ∈ gameteSimplex KA KB) : W z ≤ |C| :=
      (le_abs_self _).trans ((hC z hz).trans (le_abs_self _))
    let L := (2 * |B| + |(t : ℝ)-s| * |C|) * ‖H‖
    have hL : 0 ≤ L := by dsimp [L]; positivity
    have hmain : ∀ ε : ℝ, 0 < ε → |∫ w, defect v w ∂P| ≤ L*ε := by
      intro ε hε
      obtain ⟨p, hp0, hp1, hp2⟩ := happrox v hv ε hε
      let vp : ℝ → ℝ := fun y => p.eval y
      have hvp : ContDiff ℝ 2 vp := by
        simpa only [vp, Polynomial.aeval_def, Algebra.algebraMap_self, Polynomial.eval₂_id] using
          Polynomial.contDiff_aeval (𝕜 := ℝ) p 2
      have hzero : (∫ w, defect vp w ∂P) = 0 := by
        have heval' (z : G → ℝ) : MvPolynomial.eval z (f * e p) = F vp z := by
          simp [map_mul, heval, F, V, vp]
        have hm := hP.2.2 (f * e p) s t hst k r hr H
        calc
          _ = ∫ w, (MvPolynomial.eval (w t) (f * e p) -
              MvPolynomial.eval (w s) (f * e p) -
              ∫ u in (s : ℝ)..t, MvPolynomial.eval (w u.toNNReal)
                (twoLocusGenerator 0 0 rho piA piB i0 sigma (f * e p))) *
                H (fun j => w (r j)) ∂P := by
            apply integral_congr_ae
            filter_upwards [hP.2.1] with w hw
            have hi : (∫ u in (s : ℝ)..t, MvPolynomial.eval (w u.toNNReal)
                (twoLocusGenerator 0 0 rho piA piB i0 sigma (f * e p))) =
                ∫ u in (s : ℝ)..t, A vp (w u.toNNReal) := by
              apply intervalIntegral.integral_congr
              intro u _
              exact hpoly _ (hw _) p
            simp only [heval', hi, defect, HH]
          _ = 0 := hm
      have hFerr {z : G → ℝ} (hz : z ∈ gameteSimplex KA KB) :
          |F vp z-F v z| ≤ |B| *ε := by
        have he : F vp z-F v z = V z * (p.eval (Y z)-v (Y z)) := by dsimp [F,vp]; ring
        rw [he, abs_mul]
        exact mul_le_mul ((hB z hz).trans (le_abs_self B)) (hp0 _ (hgeom hz))
          (abs_nonneg _) (abs_nonneg _)
      have hAerr {z : G → ℝ} (hz : z ∈ gameteSimplex KA KB) :
          |A vp z-A v z| ≤ |C| *ε := by
        have hy := hgeom hz
        have hdp : deriv vp = fun y => p.derivative.eval y := funext fun y => p.deriv
        have he : A vp z-A v z =
            c0 z*(p.eval (Y z)-v (Y z))+
            c1 z*(p.derivative.eval (Y z)-deriv v (Y z))+
            c2 z*(p.derivative.derivative.eval (Y z)-deriv (deriv v) (Y z)) := by
          dsimp only [A]
          rw [hdp]
          simp only [Polynomial.deriv, vp]
          ring
        rw [he]
        calc
          _ ≤ |c0 z*(p.eval (Y z)-v (Y z))|+
              |c1 z*(p.derivative.eval (Y z)-deriv v (Y z))|+
              |c2 z*(p.derivative.derivative.eval (Y z)-deriv (deriv v) (Y z))| :=
            (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
          _ ≤ W z * ε := by
            simp only [abs_mul, W, add_mul]
            gcongr
            · exact hp0 _ hy
            · exact hp1 _ hy
            · exact hp2 _ hy
          _ ≤ _ := mul_le_mul_of_nonneg_right (hWb hz) hε.le
      have hbound : ∀ᵐ w ∂P, ‖defect vp w-defect v w‖ ≤ L*ε := by
        filter_upwards [hP.2.1] with w hw
        have hj : |(∫ u in (s : ℝ)..t, A vp (w u.toNNReal)) -
            ∫ u in (s : ℝ)..t, A v (w u.toNNReal)| ≤ |C| *ε* |(t : ℝ)-s| := by
          rw [← intervalIntegral.integral_sub
            (f := fun u : ℝ => A vp (w u.toNNReal))
            (g := fun u : ℝ => A v (w u.toNNReal))
            (((hAc vp hvp).comp
              (w.continuous.comp continuous_real_toNNReal)).intervalIntegrable _ _)
            (((hAc v hv).comp
              (w.continuous.comp continuous_real_toNNReal)).intervalIntegrable _ _)]
          simpa only [Real.norm_eq_abs] using
            (intervalIntegral.norm_integral_le_of_norm_le_const
              (f := fun u : ℝ => A vp (w u.toNNReal)-A v (w u.toNNReal))
              (a := (s : ℝ)) (b := (t : ℝ)) (C := |C| *ε)
              (fun u _ => hAerr (hw _)))
        have he : defect vp w-defect v w =
            ((F vp (w t)-F v (w t))-(F vp (w s)-F v (w s))-
              ((∫ u in (s : ℝ)..t,A vp (w u.toNNReal))-
                ∫ u in (s : ℝ)..t,A v (w u.toNNReal)))*HH w := by dsimp [defect]; ring
        rw [he, norm_mul, Real.norm_eq_abs]
        have hb := (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans
          (add_le_add (hFerr (hw t)) (hFerr (hw s)))) hj)
        calc
          _ ≤ (|B| *ε+|B| *ε+|C| *ε* |(t : ℝ)-s|)*‖H‖ :=
            mul_le_mul hb (hHHb w) (norm_nonneg _) (by positivity)
          _ = L*ε := by dsimp [L]; ring
      have he := norm_integral_le_of_norm_le_const hbound
      rw [integral_sub (hdefI vp hvp) (hdefI v hv),hzero,zero_sub,
        norm_neg,probReal_univ,mul_one] at he
      exact he
    apply abs_eq_zero.mp
    apply le_antisymm _ (abs_nonneg _)
    by_contra hn
    have hp : 0 < |∫ w, defect v w ∂P| := lt_of_not_ge hn
    have he := hmain (|∫ w, defect v w ∂P| /(L+1)) (div_pos hp (by positivity))
    have hlt : L*(|∫ w, defect v w ∂P| /(L+1)) < |∫ w, defect v w ∂P| := by
      have heq := div_mul_cancel₀ (|∫ w, defect v w ∂P|) (by positivity : L+1 ≠ 0)
      nlinarith
    exact (not_lt_of_ge he) hlt
  let g : ℝ → ℝ := fun y => Real.exp (-sigma * y)
  have hg : ContDiff ℝ 2 g := by dsimp only [g]; fun_prop
  have hgder (y : ℝ) : HasDerivAt g (-sigma * g y) y := by
    convert ((hasDerivAt_id y).const_mul (-sigma)).exp using 1 <;>
      first | rfl | (simp only [g, id_eq]; ring)
  have hgd1 : deriv g = fun y => -sigma * g y := funext fun y => (hgder y).deriv
  have hgd2 (y : ℝ) : deriv (deriv g) y = sigma^2 * g y := by
    rw [hgd1]
    convert ((hgder y).const_mul (-sigma)).deriv using 1
    ring
  have hflip (z : G → ℝ) : c0 z - 2*sigma*D z =
      MvPolynomial.eval z (twoLocusGenerator 0 0 rho piA piB i0 (-sigma) f) := by
    dsimp only [c0, D]
    simp only [twoLocusGenerator, map_add, map_mul, MvPolynomial.eval_C]
    ring
  have hgen (z : G → ℝ) : A g z =
      g (Y z) * MvPolynomial.eval z
        (twoLocusGenerator 0 0 rho piA piB i0 (-sigma) f) := by
    rw [← hflip]
    dsimp only [A, c1, c2]
    rw [hgd2, hgd1]
    dsimp only
    ring
  have hm := hmix g hg s t hst k r hr h
  calc
    _ = ∫ w : E, (F g (w t)-F g (w s)-
        ∫ u in (s : ℝ)..t,A g (w u.toNNReal))*h (fun j => w (r j)) ∂P := by
      apply integral_congr_ae
      filter_upwards [] with w
      have hi : (∫ u in (s : ℝ)..t,A g (w u.toNNReal)) =
          ∫ u in (s : ℝ)..t, g (Y (w u.toNNReal))*MvPolynomial.eval (w u.toNNReal)
            (twoLocusGenerator 0 0 rho piA piB i0 (-sigma) f) := by
        apply intervalIntegral.integral_congr
        intro u _
        exact hgen _
      rw [hi]
      dsimp only [F, V, g]
      ring
    _ = 0 := hm.2

end Rhone.Diffusion
