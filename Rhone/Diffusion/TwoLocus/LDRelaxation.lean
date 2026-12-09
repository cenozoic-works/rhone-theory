/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Rhone.Diffusion.TwoLocus.CompleteLinkage
public import Rhone.Diffusion.TwoLocusMaximumPrinciple
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! # Exact finite-allele two-locus linkage disequilibrium regression. -/

@[expose] public section

namespace Rhone.Diffusion

open MeasureTheory MvPolynomial Filter Topology Set Finset
open scoped NNReal BoundedContinuousFunction

/-- Source: durrett2008, Thm 8.8, p. 324; durrett2008, sec. 8.2.3, p. 329. -/
theorem twoLocusGenerator_ld_eigenfunction
    {KA KB : ℕ} (thetaA thetaB rho : ℝ)
    {piA : Fin KA → ℝ} {piB : Fin KB → ℝ}
    (hPiA : ∑ i, piA i = 1) (hPiB : ∑ j, piB j = 1)
    (i0 i : Fin KA) (j : Fin KB)
    {x : Fin KA × Fin KB → ℝ} (hx : ∑ g, x g = 1) :
    MvPolynomial.eval x (twoLocusGenerator thetaA thetaB rho piA piB i0 0
      (MvPolynomial.X (i, j) - margA (KB := KB) i * margB (KA := KA) j)) =
      -(2 + thetaA + thetaB + rho) *
        (x (i, j) - (∑ b, x (i, b)) * (∑ a, x (a, j))) := by
  classical
  let q : MvPolynomial (Fin KA × Fin KB) ℝ := X (i, j) - margA i * margB j
  have hfirst (g : Fin KA × Fin KB) :
      pderiv g q = (if g = (i, j) then 1 else 0) -
        (if g.1 = i then margB j else 0) - (if g.2 = j then margA i else 0) := by
    simp only [q, map_sub, Derivation.leibniz, pderiv_X, pderiv_margA, pderiv_margB]
    split_ifs <;> simp_all <;> ring
  have hsecond (g l : Fin KA × Fin KB) :
      pderiv g (pderiv l q) =
        -(if l.1 = i then if g.2 = j then 1 else 0 else 0) -
          (if l.2 = j then if g.1 = i then 1 else 0 else 0) := by
    rw [hfirst]
    simp only [map_sub, apply_ite, pderiv_one, map_zero, pderiv_margA, pderiv_margB]
    split_ifs <;> ring_nf
  have hcov : MvPolynomial.eval x
      (∑ g, ∑ l, X g * (C (if g = l then (1 : ℝ) else 0) - X l) *
        pderiv g (pderiv l q)) =
      -2 * (x (i, j) - (∑ b, x (i, b)) * (∑ a, x (a, j))) := by
    have he (g l : Fin KA × Fin KB) :
        MvPolynomial.eval x (pderiv g (pderiv l q)) =
          -(if l.1 = i then if g.2 = j then (1 : ℝ) else 0 else 0) -
            (if l.2 = j then if g.1 = i then (1 : ℝ) else 0 else 0) := by
      rw [hsecond]
      split_ifs <;> simp
    simp only [map_sum, map_mul, map_sub, eval_X, eval_C, he]
    simp only [mul_sub, mul_neg, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
    simp [Fintype.sum_prod_type, mul_ite, Finset.sum_sub_distrib,
      Prod.mk.injEq, ite_and]
    simp only [← Finset.mul_sum, ← Finset.sum_mul]
    ring_nf
  have hdrift : MvPolynomial.eval x
      (∑ g, neutralDrift thetaA thetaB rho piA piB g * pderiv g q) =
      MvPolynomial.eval x (neutralDrift thetaA thetaB rho piA piB (i, j)) -
        thetaA * (piA i - MvPolynomial.eval x (margA i)) *
          MvPolynomial.eval x (margB j) -
        thetaB * (piB j - MvPolynomial.eval x (margB j)) *
          MvPolynomial.eval x (margA i) := by
    have he (g : Fin KA × Fin KB) : MvPolynomial.eval x (pderiv g q) =
        (if g = (i, j) then (1 : ℝ) else 0) -
          (if g.1 = i then MvPolynomial.eval x (margB j) else 0) -
          (if g.2 = j then MvPolynomial.eval x (margA i) else 0) := by
      rw [hfirst]
      split_ifs <;> simp
    simp only [map_sum, map_mul, he, mul_sub, Finset.sum_sub_distrib]
    simp only [mul_ite, mul_one, mul_zero]
    simp only [Fintype.sum_prod_type, Prod.mk.injEq, ite_and]
    simp only [Finset.sum_ite_irrel, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, Finset.sum_const_zero]
    simp only [← Finset.sum_mul]
    have hs : (∑ a : Fin KA, ∑ b : Fin KB,
        if a = i then MvPolynomial.eval x
          (neutralDrift thetaA thetaB rho piA piB (a, b)) *
            MvPolynomial.eval x (margB j) else 0) =
        (∑ b : Fin KB, MvPolynomial.eval x
          (neutralDrift thetaA thetaB rho piA piB (i, b))) *
            MvPolynomial.eval x (margB j) := by
      rw [Finset.sum_comm]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      rw [Finset.sum_mul]
    rw [hs]
    rw [sum_eval_neutralDrift_row thetaA thetaB rho piA hPiB hx i]
    rw [sum_eval_neutralDrift_col thetaA thetaB rho piB hPiA hx j]
    ring_nf
  change MvPolynomial.eval x (twoLocusGenerator thetaA thetaB rho piA piB i0 0 q) = _
  simp only [twoLocusGenerator, map_zero, zero_mul, add_zero, neutralGenerator, map_add]
  rw [hcov, hdrift, eval_neutralDrift]
  simp only [margA, margB, map_sum, eval_X]
  ring

/-- Source: durrett2008, Thm 8.8, p. 324; durrett2008, sec. 8.2.3, p. 329. -/
theorem twoLocus_ld_history_relaxation
    {KA KB : ℕ} {thetaA thetaB rho : ℝ}
    (hThetaA : 0 ≤ thetaA) (hThetaB : 0 ≤ thetaB) (hRho : 0 ≤ rho)
    {piA : Fin KA → ℝ} {piB : Fin KB → ℝ}
    (hPiA : ∑ i, piA i = 1) (hPiB : ∑ j, piB j = 1)
    (i0 i : Fin KA) (j : Fin KB)
    {x0 : gameteSimplex KA KB}
    {P : Measure C(ℝ≥0, Fin KA × Fin KB → ℝ)}
    (hP : IsProbabilityMeasure P ∧
      (∀ᵐ w ∂P, w 0 = (x0 : Fin KA × Fin KB → ℝ)) ∧
      (∀ᵐ w ∂P, ∀ t : ℝ≥0, w t ∈ gameteSimplex KA KB) ∧
      (∀ f : MvPolynomial (Fin KA × Fin KB) ℝ,
        ∀ s t : ℝ≥0, s ≤ t →
        ∀ (k : ℕ) (r : Fin k → ℝ≥0), (∀ l, r l ≤ s) →
        ∀ h : (Fin k → Fin KA × Fin KB → ℝ) →ᵇ ℝ,
          (∫ w, (MvPolynomial.eval (w t) f - MvPolynomial.eval (w s) f -
            ∫ u in (s : ℝ)..t, MvPolynomial.eval (w u.toNNReal)
              (twoLocusGenerator thetaA thetaB rho piA piB i0 0 f)) *
              h (fun l => w (r l)) ∂P) = 0))
    (s t : ℝ≥0) (hst : s ≤ t)
    (k : ℕ) (r : Fin k → ℝ≥0) (hr : ∀ l, r l ≤ s)
    (h : (Fin k → Fin KA × Fin KB → ℝ) →ᵇ ℝ) :
    let D : (Fin KA × Fin KB → ℝ) → ℝ := fun z =>
      z (i, j) - (∑ b, z (i, b)) * (∑ a, z (a, j))
    (∫ w, D (w t) * h (fun l => w (r l)) ∂P) =
      Real.exp (-(2 + thetaA + thetaB + rho) * ((t : ℝ) - s)) *
        (∫ w, D (w s) * h (fun l => w (r l)) ∂P)
 := by
  classical
  let G := Fin KA × Fin KB
  let E := C(ℝ≥0, G → ℝ)
  let q : MvPolynomial G ℝ := X (i, j) - margA i * margB j
  let D : (G → ℝ) → ℝ := fun z =>
    z (i, j) - (∑ b, z (i, b)) * (∑ a, z (a, j))
  let lam : ℝ := 2 + thetaA + thetaB + rho
  have hlam : 0 ≤ lam := by dsimp only [lam]; linarith
  let H : E → ℝ := fun w => h (fun l => w (r l))
  let Y : ℝ → E → ℝ := fun u w => D (w u.toNNReal) * H w
  let m : ℝ → ℝ := fun u => ∫ w, Y u w ∂P
  have heval (z : G → ℝ) : MvPolynomial.eval z q = D z := by
    simp [q, D, margA, margB]
  have hDc : Continuous D := by
    have hc := MvPolynomial.continuous_eval q
    simpa only [heval] using hc
  have hHc : Continuous H :=
    h.continuous.comp (continuous_pi fun l => continuous_eval_const (r l))
  have hHb (w : E) : ‖H w‖ ≤ ‖h‖ := h.norm_coe_le_norm _
  have hYjoint : Continuous (Function.uncurry Y) := by
    dsimp only [Function.uncurry, Y]
    exact (hDc.comp (continuous_eval.comp
      (continuous_snd.prodMk (continuous_real_toNNReal.comp continuous_fst)))).mul
      (hHc.comp continuous_snd)
  have hYc (u : ℝ) : Continuous (Y u) := hYjoint.comp (continuous_const.prodMk continuous_id)
  have hYtime (w : E) : Continuous (fun u => Y u w) :=
    hYjoint.comp (continuous_id.prodMk continuous_const)
  let : IsProbabilityMeasure P := hP.1
  obtain ⟨B, hB⟩ := isCompact_gameteSimplex.exists_bound_of_continuousOn hDc.continuousOn
  have hYbound (u : ℝ) : ∀ᵐ w ∂P, ‖Y u w‖ ≤ |B| * ‖h‖ := by
    filter_upwards [hP.2.2.1] with w hw
    dsimp only [Y]
    rw [norm_mul]
    exact mul_le_mul ((hB _ (hw _)).trans (le_abs_self B)) (hHb w)
      (norm_nonneg _) (abs_nonneg B)
  have hYint (u : ℝ) : Integrable (Y u) P :=
    Integrable.of_bound (hYc u).aestronglyMeasurable (|B| * ‖h‖) (hYbound u)
  have hmc : Continuous m := continuous_of_dominated
    (fun u => (hYc u).aestronglyMeasurable) hYbound
    (integrable_const (|B| * ‖h‖)) (Eventually.of_forall hYtime)
  have hgen (z : G → ℝ) (hz : z ∈ gameteSimplex KA KB) :
      MvPolynomial.eval z (twoLocusGenerator thetaA thetaB rho piA piB i0 0 q) =
        -lam * D z :=
    twoLocusGenerator_ld_eigenfunction thetaA thetaB rho hPiA hPiB i0 i j hz.2
  have hmEq (u : ℝ) (hu : (s : ℝ) ≤ u) :
      m u = m s + ∫ v in (s : ℝ)..u, -lam * m v := by
    have hu0 : 0 ≤ u := s.coe_nonneg.trans hu
    let F : ℝ → E → ℝ := fun v w => -lam * Y v w
    have hFc : Continuous (Function.uncurry F) := continuous_const.mul hYjoint
    have hFbound (v : ℝ) : ∀ᵐ w ∂P, ‖F v w‖ ≤ |lam| * (|B| * ‖h‖) := by
      filter_upwards [hYbound v] with w hw
      simpa only [F, norm_mul, Real.norm_eq_abs, abs_neg] using
        mul_le_mul_of_nonneg_left hw (abs_nonneg lam)
    have hprod : Integrable (Function.uncurry F)
        ((volume.restrict (uIoc (s : ℝ) u)).prod P) := by
      have : IsFiniteMeasure (volume.restrict (uIoc (s : ℝ) u)) := by
        rw [uIoc_of_le hu]
        infer_instance
      apply Integrable.of_bound hFc.aestronglyMeasurable (|lam| * (|B| * ‖h‖))
      exact (Measure.ae_prod_iff_ae_ae
        (isClosed_le hFc.norm continuous_const).measurableSet).2
        (Eventually.of_forall hFbound)
    have hswap : (∫ v in (s : ℝ)..u, -lam * m v) =
        ∫ w, (∫ v in (s : ℝ)..u, F v w) ∂P := by
      have he (v : ℝ) : -lam * m v = ∫ w, F v w ∂P :=
        (integral_const_mul (-lam) (Y v)).symm
      simp_rw [he]
      exact intervalIntegral_integral_swap hprod
    have hFint : Integrable (fun w => ∫ v in (s : ℝ)..u, F v w) P := by
      simp_rw [intervalIntegral.integral_of_le hu]
      simpa only [uIoc_of_le hu, Function.uncurry] using hprod.integral_prod_right
    have hsu : s ≤ u.toNNReal := by
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hu0]
      exact hu
    have hmp := hP.2.2.2 q s u.toNNReal hsu k r hr h
    have hmp' : (∫ w, Y u w - Y s w - (∫ v in (s : ℝ)..u, F v w) ∂P) = 0 := by
      apply (integral_congr_ae ?_).trans hmp
      filter_upwards [hP.2.2.1] with w hw
      simp only [heval, Real.coe_toNNReal _ hu0, Y, H, Real.toNNReal_coe]
      simp only [sub_mul]
      rw [← intervalIntegral.integral_mul_const]
      congr 1
      apply intervalIntegral.integral_congr
      intro v hv
      simp only [F, Y, hgen _ (hw _)]
      ring
    have hs1 := integral_sub ((hYint u).sub (hYint s)) hFint
    have hs2 := integral_sub (hYint u) (hYint s)
    change (∫ w, Y u w - Y s w - (∫ v in (s : ℝ)..u, F v w) ∂P) =
      (∫ w, Y u w - Y s w ∂P) -
        ∫ w, (∫ v in (s : ℝ)..u, F v w) ∂P at hs1
    change (∫ w, Y u w - Y s w ∂P) = m u - m s at hs2
    rw [hs1, hs2] at hmp'
    change m u - m s - ∫ w, (∫ v in (s : ℝ)..u, F v w) ∂P = 0 at hmp'
    rw [← hswap] at hmp'
    linarith
  have hderiv (u : ℝ) (hu : (s : ℝ) ≤ u) :
      HasDerivWithinAt m (-lam * m u) (Ici u) u := by
    have hc : Continuous (fun z => -lam * m z) := continuous_const.mul hmc
    have hd := (hc.integral_hasStrictDerivAt (s : ℝ) u).hasDerivAt
      |>.hasDerivWithinAt (s := Ici u)
    have hd' := hd.const_add (m s)
    exact hd'.congr_of_mem (fun z hz => hmEq z (hu.trans hz)) self_mem_Ici
  let v : ℝ → ℝ := fun u => Real.exp (-lam * (u - s)) * m s
  have hvc : Continuous v := by dsimp only [v]; fun_prop
  have hvderiv (u : ℝ) : HasDerivAt v (-lam * v u) u := by
    have hd := (((hasDerivAt_id u).sub_const (s : ℝ)).const_mul (-lam)).exp
    have hd := hd.mul_const (m s)
    convert hd using 1 <;> dsimp only [v, id_eq]
    ring_nf
  have hvstart : v s = m s := by simp [v]
  have hdif (u : ℝ) (hu : u ∈ Ico (s : ℝ) t) :
      HasDerivWithinAt (fun z => m z - v z) (-lam * (m u - v u)) (Ici u) u := by
    convert (hderiv u hu.1).sub (hvderiv u).hasDerivWithinAt using 1
    ring_nf
  have hzero := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
    (f := fun z => m z - v z) (K := lam)
    (hmc.sub hvc).continuousOn hdif (by rw [hvstart, sub_self])
    (fun u _ => by rw [norm_mul, Real.norm_eq_abs, abs_neg, abs_of_nonneg hlam])
    (t : ℝ) ⟨by exact_mod_cast hst, le_rfl⟩
  have hmt : m t = v t := sub_eq_zero.mp hzero
  simpa only [m, Y, D, H, v, lam, Real.toNNReal_coe] using hmt

end Rhone.Diffusion
