/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Rhone.Diffusion.TwoLocus.LDFluctuationGenerator
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Analysis.Calculus.Deriv.Prod

/-! # Exact neutral linkage disequilibrium fluctuations in physical time. -/

@[expose] public section

namespace Rhone.Diffusion

open MeasureTheory MvPolynomial Filter Topology Set Finset NormedSpace
open scoped NNReal BoundedContinuousFunction Matrix

/--
Source: durrett2008, eq. (8.9), p. 327. -/
theorem twoLocus_ld_fluctuation_history_evolution
    {rho : ℝ} (_hRho : 0 ≤ rho)
    {piA piB : Fin 2 → ℝ}
    (i0 : Fin 2) {z0 : gameteSimplex 2 2}
    {P : Measure C(ℝ≥0, Fin 2 × Fin 2 → ℝ)}
    (hP : IsProbabilityMeasure P ∧
      (∀ᵐ w ∂P, w 0 = (z0 : Fin 2 × Fin 2 → ℝ)) ∧
      (∀ᵐ w ∂P, ∀ t : ℝ≥0, w t ∈ gameteSimplex 2 2) ∧
      (∀ f : MvPolynomial (Fin 2 × Fin 2) ℝ,
        ∀ s t : ℝ≥0, s ≤ t →
        ∀ (k : ℕ) (r : Fin k → ℝ≥0), (∀ l, r l ≤ s) →
        ∀ h : (Fin k → Fin 2 × Fin 2 → ℝ) →ᵇ ℝ,
          (∫ w, (MvPolynomial.eval (w t) f - MvPolynomial.eval (w s) f -
            ∫ u in (s : ℝ)..t, MvPolynomial.eval (w u.toNNReal)
              (twoLocusGenerator 0 0 rho piA piB i0 0 f)) *
              h (fun l => w (r l)) ∂P) = 0))
    (s t : ℝ≥0) (hst : s ≤ t)
    (k : ℕ) (r : Fin k → ℝ≥0) (hr : ∀ l, r l ≤ s)
    (h : (Fin k → Fin 2 × Fin 2 → ℝ) →ᵇ ℝ) :
    let m : ℝ≥0 → Fin 3 → ℝ := fun u a =>
      ∫ w, MvPolynomial.eval (w u) (twoLocusLDFluctuationPolynomial a) *
        h (fun l => w (r l)) ∂P
    m t = (NormedSpace.exp (((t : ℝ) - s) • twoLocusLDFluctuationMatrix rho)) *ᵥ m s
 := by
  classical
  generalize hfeq : twoLocusLDFluctuationPolynomial = f
  generalize hMeq : twoLocusLDFluctuationMatrix rho = M
  let G := Fin 2 × Fin 2
  let E := C(ℝ≥0, G → ℝ)
  let H : E → ℝ := fun w => h (fun l => w (r l))
  let Y : Fin 3 → ℝ → E → ℝ := fun a u w => MvPolynomial.eval (w u.toNNReal) (f a) * H w
  let m : ℝ → Fin 3 → ℝ := fun u a => ∫ w, Y a u w ∂P
  have hHc : Continuous H :=
    h.continuous.comp (continuous_pi fun l => continuous_eval_const (r l))
  have hHb (w : E) : ‖H w‖ ≤ ‖h‖ := h.norm_coe_le_norm _
  have hYjoint (a : Fin 3) : Continuous (Function.uncurry (Y a)) := by
    dsimp only [Function.uncurry, Y]
    exact ((MvPolynomial.continuous_eval (f a)).comp (continuous_eval.comp
      (continuous_snd.prodMk (continuous_real_toNNReal.comp continuous_fst)))).mul
      (hHc.comp continuous_snd)
  have hYc (a : Fin 3) (u : ℝ) : Continuous (Y a u) := by
    change Continuous (fun w : E => MvPolynomial.eval (w u.toNNReal) (f a) * H w)
    exact ((MvPolynomial.continuous_eval (f a)).comp
      (continuous_eval_const u.toNNReal)).mul hHc
  have hYtime (a : Fin 3) (w : E) : Continuous (fun u => Y a u w) := by
    change Continuous (fun u : ℝ => MvPolynomial.eval (w u.toNNReal) (f a) * H w)
    exact ((MvPolynomial.continuous_eval (f a)).comp
      (w.continuous.comp continuous_real_toNNReal)).mul continuous_const
  let : IsProbabilityMeasure P := hP.1
  have hgen {z : G → ℝ} (hz : z ∈ gameteSimplex 2 2) (a : Fin 3) :
      MvPolynomial.eval z (twoLocusGenerator 0 0 rho piA piB i0 0 (f a)) =
        ∑ b, M a b * MvPolynomial.eval z (f b) := by
    rw [← hfeq, ← hMeq]
    exact twoLocusGenerator_ld_fluctuation rho piA piB i0 hz.2 a
  have hBound (a : Fin 3) : ∃ B : ℝ,
      ∀ z ∈ gameteSimplex 2 2, ‖MvPolynomial.eval z (f a)‖ ≤ B :=
    isCompact_gameteSimplex.exists_bound_of_continuousOn
      (MvPolynomial.continuous_eval (f a)).continuousOn
  choose B hB using hBound
  have hYbound (a : Fin 3) (u : ℝ) : ∀ᵐ w ∂P, ‖Y a u w‖ ≤ |B a| * ‖h‖ := by
    filter_upwards [hP.2.2.1] with w hw
    dsimp only [Y]
    rw [norm_mul]
    exact mul_le_mul ((hB a _ (hw _)).trans (le_abs_self (B a))) (hHb w)
      (norm_nonneg _) (abs_nonneg (B a))
  have hYint (a : Fin 3) (u : ℝ) : Integrable (Y a u) P :=
    Integrable.of_bound (hYc a u).aestronglyMeasurable (|B a| * ‖h‖) (hYbound a u)
  have hmc (a : Fin 3) : Continuous (fun u => m u a) := continuous_of_dominated
    (fun u => (hYc a u).aestronglyMeasurable) (hYbound a)
    (integrable_const (|B a| * ‖h‖)) (Eventually.of_forall (hYtime a))
  have hmv : Continuous m := continuous_pi hmc
  let F : Fin 3 → ℝ → E → ℝ := fun a u w => ∑ b, M a b * Y b u w
  have hFc (a : Fin 3) : Continuous (Function.uncurry (F a)) :=
    continuous_finsetSum _ fun b _ => continuous_const.mul (hYjoint b)
  have hFbound (a : Fin 3) (u : ℝ) :
      ∀ᵐ w ∂P, ‖F a u w‖ ≤ ∑ b, |M a b| * (|B b| * ‖h‖) := by
    have hb : ∀ᵐ w ∂P, ∀ b : Fin 3, ‖Y b u w‖ ≤ |B b| * ‖h‖ :=
      ae_all_iff.mpr fun b => hYbound b u
    filter_upwards [hb] with w hw
    calc
      ‖F a u w‖ ≤ ∑ b, ‖M a b * Y b u w‖ := norm_sum_le _ _
      _ ≤ ∑ b, |M a b| * (|B b| * ‖h‖) := by
        apply Finset.sum_le_sum
        intro b _
        rw [norm_mul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (hw b) (abs_nonneg _)
  have hFint (a : Fin 3) (u : ℝ) : Integrable (F a u) P :=
    integrable_finsetSum _ fun b _ => (hYint b u).const_mul (M a b)
  have hmeanF (a : Fin 3) (u : ℝ) : (∫ w, F a u w ∂P) = (M *ᵥ m u) a := by
    rw [show (fun w => F a u w) = fun w => ∑ b, M a b * Y b u w from rfl]
    rw [integral_finsetSum _ fun b _ => (hYint b u).const_mul (M a b)]
    simp only [integral_const_mul, Matrix.mulVec, dotProduct, m]
    rfl
  have hmEq (u : ℝ) (hu : (s : ℝ) ≤ u) (a : Fin 3) :
      m u a = m s a + ∫ v in (s : ℝ)..u, (M *ᵥ m v) a := by
    have hu0 : 0 ≤ u := s.coe_nonneg.trans hu
    have hprod : Integrable (Function.uncurry (F a))
        ((volume.restrict (uIoc (s : ℝ) u)).prod P) := by
      have : IsFiniteMeasure (volume.restrict (uIoc (s : ℝ) u)) := by
        rw [uIoc_of_le hu]
        infer_instance
      apply Integrable.of_bound (hFc a).aestronglyMeasurable
        (∑ b, |M a b| * (|B b| * ‖h‖))
      exact (Measure.ae_prod_iff_ae_ae
        (isClosed_le (hFc a).norm continuous_const).measurableSet).2
        (Eventually.of_forall (hFbound a))
    have hswap : (∫ v in (s : ℝ)..u, (M *ᵥ m v) a) =
        ∫ w, (∫ v in (s : ℝ)..u, F a v w) ∂P := by
      simp_rw [← hmeanF]
      exact intervalIntegral_integral_swap hprod
    have hJint : Integrable (fun w => ∫ v in (s : ℝ)..u, F a v w) P := by
      simp_rw [intervalIntegral.integral_of_le hu]
      simpa only [uIoc_of_le hu, Function.uncurry] using hprod.integral_prod_right
    have hsu : s ≤ u.toNNReal := by
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hu0]
      exact hu
    have hmp := hP.2.2.2 (f a) s u.toNNReal hsu k r hr h
    have hmp' : (∫ w, Y a u w - Y a s w - (∫ v in (s : ℝ)..u, F a v w) ∂P) = 0 := by
      apply (integral_congr_ae ?_).trans hmp
      filter_upwards [hP.2.2.1] with w hw
      simp only [Real.coe_toNNReal _ hu0, Y, H, Real.toNNReal_coe, sub_mul]
      rw [← intervalIntegral.integral_mul_const]
      congr 1
      apply intervalIntegral.integral_congr
      intro v hv
      change F a v w = MvPolynomial.eval (w v.toNNReal)
        (twoLocusGenerator 0 0 rho piA piB i0 0 (f a)) * H w
      rw [hgen (hw v.toNNReal) a]
      simp only [F, Y, H, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro b _
      ring
    have hs1 := integral_sub ((hYint a u).sub (hYint a s)) hJint
    have hs2 := integral_sub (hYint a u) (hYint a s)
    change (∫ w, Y a u w - Y a s w - (∫ v in (s : ℝ)..u, F a v w) ∂P) =
      (∫ w, Y a u w - Y a s w ∂P) -
        ∫ w, (∫ v in (s : ℝ)..u, F a v w) ∂P at hs1
    change (∫ w, Y a u w - Y a s w ∂P) = m u a - m s a at hs2
    rw [hs1, hs2] at hmp'
    change m u a - m s a - ∫ w, (∫ v in (s : ℝ)..u, F a v w) ∂P = 0 at hmp'
    rw [← hswap] at hmp'
    linarith
  let L : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
    LinearMap.toContinuousLinearMap M.mulVecLin
  have hLc (u : ℝ) : L (m u) = M *ᵥ m u := rfl
  have hLmc : Continuous (fun u => L (m u)) := L.continuous.comp hmv
  have hderiv (u : ℝ) (hu : (s : ℝ) ≤ u) :
      HasDerivWithinAt m (M *ᵥ m u) (Ici u) u := by
    apply hasDerivWithinAt_pi.mpr
    intro a
    have hc : Continuous (fun z => (M *ᵥ m z) a) :=
      (continuous_apply a).comp hLmc
    have hd := (hc.integral_hasStrictDerivAt (s : ℝ) u).hasDerivAt
      |>.hasDerivWithinAt (s := Ici u)
    have hd' := hd.const_add (m s a)
    exact hd'.congr_of_mem (fun z hz => hmEq z (hu.trans hz) a) self_mem_Ici
  have hExp (u : ℝ) (a b : Fin 3) :
      HasDerivAt (fun z : ℝ => (exp ((z - (s : ℝ)) • M)) a b)
        ((M * exp ((u - s) • M)) a b) u := by
    open scoped Matrix.Norms.Operator in
    have hd := ((LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℝ a b)).hasFDerivAt
      (x := exp (((u : ℝ) - s) • M))).comp_hasDerivAt (u - s)
        (hasDerivAt_exp_smul_const' (𝕂 := ℝ) M (u - s))
    have hc := hd.comp u ((hasDerivAt_id u).sub_const (s : ℝ))
    convert! hc using 1
    simp only [mul_one]
    rfl
  let v : ℝ → Fin 3 → ℝ := fun u => (exp ((u - s) • M)) *ᵥ m s
  have hvderiv (u : ℝ) : HasDerivAt v (M *ᵥ v u) u := by
    change HasDerivAt v (M *ᵥ ((exp ((u - s) • M)) *ᵥ m s)) u
    rw [Matrix.mulVec_mulVec]
    apply hasDerivAt_pi.mpr
    intro a
    have hd := HasDerivAt.fun_sum (u := Finset.univ)
      (fun b _ => (hExp u a b).mul_const (m s b))
    simpa only [v, Matrix.mulVec, dotProduct] using hd
  have hvc : Continuous v := continuous_iff_continuousAt.mpr fun u =>
    (hvderiv u).continuousAt
  have hvstart : v s = m s := by simp [v]
  have hdif (u : ℝ) (hu : u ∈ Ico (s : ℝ) t) :
      HasDerivWithinAt (fun z => m z - v z) (M *ᵥ (m u - v u)) (Ici u) u := by
    apply hasDerivWithinAt_pi.mpr
    intro a
    have hm' := hasDerivWithinAt_pi.mp (hderiv u hu.1) a
    have hv' := hasDerivAt_pi.mp (hvderiv u) a
    convert! hm'.sub hv'.hasDerivWithinAt using 1
    simp only [Matrix.mulVec_sub, Pi.sub_apply]
  have hzero := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
    (f := fun z => m z - v z) (K := ‖L‖)
    (hmv.sub hvc).continuousOn hdif (by rw [hvstart, sub_self])
    (fun u _ => by
      change ‖L (m u - v u)‖ ≤ ‖L‖ * ‖m u - v u‖
      exact L.le_opNorm _)
    (t : ℝ) ⟨by exact_mod_cast hst, le_rfl⟩
  have hmt : m t = v t := sub_eq_zero.mp hzero
  simpa only [m, Y, H, v, Real.toNNReal_coe] using hmt

end Rhone.Diffusion
