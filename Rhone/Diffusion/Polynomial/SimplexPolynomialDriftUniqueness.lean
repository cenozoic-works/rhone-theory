/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/

module

public import Rhone.Diffusion.Polynomial.SimplexPolynomialMomentUniqueness
public import Rhone.Diffusion.PathSpace.VectorContinuousPathMoments
public import Rhone.Diffusion.TwoLocusMaximumPrinciple
public import Rhone.Diffusion.VectorChainLimit
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Algebra.MvPolynomial.PDeriv

/-!
# Uniqueness of simplex diffusions with polynomial drift -/

@[expose] public section

namespace Rhone.Diffusion

open MeasureTheory Filter Topology Set Probability MvPolynomial Finset
open scoped NNReal BoundedContinuousFunction

theorem simplexDiffusion_polynomialDrift_unique
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : ι → MvPolynomial ι ℝ)
    {P Q : Measure C(ℝ≥0, ι → ℝ)}
    (hP : IsProbabilityMeasure P ∧
      (∀ᵐ w ∂P, ∀ t : ℝ≥0, (∀ i, 0 ≤ w t i) ∧ ∑ i, w t i = 1) ∧
      (∀ f : MvPolynomial (ι) ℝ,
        ∀ s t : ℝ≥0, s ≤ t →
        ∀ (k : ℕ) (r : Fin k → ℝ≥0), (∀ j, r j ≤ s) →
        ∀ h : (Fin k → ι → ℝ) →ᵇ ℝ,
          (∫ w, (MvPolynomial.eval (w t) f - MvPolynomial.eval (w s) f -
            ∫ u in (s : ℝ)..t, MvPolynomial.eval (w u.toNNReal)
              (simplexDiffusionOp b f)) *
              h (fun j => w (r j)) ∂P) = 0))
    (hQ : IsProbabilityMeasure Q ∧
      (∀ᵐ w ∂Q, ∀ t : ℝ≥0, (∀ i, 0 ≤ w t i) ∧ ∑ i, w t i = 1) ∧
      (∀ f : MvPolynomial (ι) ℝ,
        ∀ s t : ℝ≥0, s ≤ t →
        ∀ (k : ℕ) (r : Fin k → ℝ≥0), (∀ j, r j ≤ s) →
        ∀ h : (Fin k → ι → ℝ) →ᵇ ℝ,
          (∫ w, (MvPolynomial.eval (w t) f - MvPolynomial.eval (w s) f -
            ∫ u in (s : ℝ)..t, MvPolynomial.eval (w u.toNNReal)
              (simplexDiffusionOp b f)) *
              h (fun j => w (r j)) ∂Q) = 0))
    (hInit : P.map (fun w : C(ℝ≥0, ι → ℝ) => w 0) =
      Q.map (fun w : C(ℝ≥0, ι → ℝ) => w 0)) :
    P = Q := by
  classical
  let : IsProbabilityMeasure P := hP.1
  let : IsProbabilityMeasure Q := hQ.1
  have hcube {x : ι → ℝ} (hx : (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1) :
      x ∈ cube ι := by
    intro i _
    exact ⟨hx.1 i, (Finset.single_le_sum (fun j _ => hx.1 j)
      (Finset.mem_univ i)).trans_eq hx.2⟩
  have hPc : ∀ᵐ w ∂P, ∀ t : ℝ≥0, w t ∈ cube ι :=
    hP.2.1.mono fun w hw t => hcube (hw t)
  have hQc : ∀ᵐ w ∂Q, ∀ t : ℝ≥0, w t ∈ cube ι :=
    hQ.2.1.mono fun w hw t => hcube (hw t)
  let V : MvPolynomial ι ℝ → (ι → ℝ) → ℝ :=
    fun p x => MvPolynomial.eval (clampVec x) p
  have hVc (p : MvPolynomial ι ℝ) : Continuous (V p) :=
    (MvPolynomial.continuous_eval p).comp continuous_clampVec
  have hVb (p : MvPolynomial ι ℝ) : ∃ C : ℝ, ∀ x, ‖V p x‖ ≤ C := by
    obtain ⟨C, hC⟩ := isCompact_cube.exists_bound_of_continuousOn
      ((MvPolynomial.continuous_eval p).continuousOn (s := cube ι))
    exact ⟨C, fun x => hC _ (clampVec_mem x)⟩
  let R : Measure C(ℝ≥0, ι → ℝ) →
      (C(ℝ≥0, ι → ℝ) → ℝ) → MvPolynomial ι ℝ → ℝ → ℝ :=
    fun M H p t => ∫ w, V p (w t.toNNReal) * H w ∂M
  have hRi (M : Measure C(ℝ≥0, ι → ℝ)) [IsFiniteMeasure M]
      (H : C(ℝ≥0, ι → ℝ) → ℝ) (hHc : Continuous H)
      (D : ℝ) (hHb : ∀ w, ‖H w‖ ≤ D) (p : MvPolynomial ι ℝ) (t : ℝ) :
      Integrable (fun w => V p (w t.toNNReal) * H w) M := by
    obtain ⟨C, hC⟩ := hVb p
    refine Integrable.of_bound (C := C * D)
      (((hVc p).comp (continuous_eval_const t.toNNReal)).mul hHc).aestronglyMeasurable
      (Eventually.of_forall fun w => ?_)
    rw [norm_mul]
    exact mul_le_mul (hC _) (hHb _) (norm_nonneg _) ((norm_nonneg _).trans (hC 0))
  have hRc (M : Measure C(ℝ≥0, ι → ℝ)) [IsFiniteMeasure M]
      (H : C(ℝ≥0, ι → ℝ) → ℝ) (hHc : Continuous H)
      (D : ℝ) (hHb : ∀ w, ‖H w‖ ≤ D) (p : MvPolynomial ι ℝ) :
      Continuous (R M H p) := by
    obtain ⟨C, hC⟩ := hVb p
    refine continuous_of_dominated
      (fun t => (hRi M H hHc D hHb p t).aestronglyMeasurable)
      (fun t => Eventually.of_forall fun w => ?_) (integrable_const (C * D))
      (Eventually.of_forall fun w => ?_)
    · rw [norm_mul]
      exact mul_le_mul (hC _) (hHb _) (norm_nonneg _) ((norm_nonneg _).trans (hC 0))
    · exact ((hVc p).comp (w.continuous.comp continuous_real_toNNReal)).mul
        continuous_const
  have hRadd (M : Measure C(ℝ≥0, ι → ℝ)) [IsFiniteMeasure M]
      (H : C(ℝ≥0, ι → ℝ) → ℝ) (hHc : Continuous H)
      (D : ℝ) (hHb : ∀ w, ‖H w‖ ≤ D)
      (p q : MvPolynomial ι ℝ) (t : ℝ) :
      R M H (p + q) t = R M H p t + R M H q t := by
    simp only [R, V, map_add, add_mul]
    exact integral_add (hRi M H hHc D hHb p t) (hRi M H hHc D hHb q t)
  have hRsub (M : Measure C(ℝ≥0, ι → ℝ)) [IsFiniteMeasure M]
      (H : C(ℝ≥0, ι → ℝ) → ℝ) (hHc : Continuous H)
      (D : ℝ) (hHb : ∀ w, ‖H w‖ ≤ D)
      (p q : MvPolynomial ι ℝ) (t : ℝ) :
      R M H (p - q) t = R M H p t - R M H q t := by
    simp only [R, V, map_sub, sub_mul]
    exact integral_sub (hRi M H hHc D hHb p t) (hRi M H hHc D hHb q t)
  have hRmul (M : Measure C(ℝ≥0, ι → ℝ)) (H : C(ℝ≥0, ι → ℝ) → ℝ)
      (c : ℝ) (p : MvPolynomial ι ℝ) (t : ℝ) :
      R M H (MvPolynomial.C c * p) t = c * R M H p t := by
    simp only [R, V, map_mul, eval_C, mul_assoc, integral_const_mul]
  have hRsumI (M : Measure C(ℝ≥0, ι → ℝ)) [IsFiniteMeasure M]
      (H : C(ℝ≥0, ι → ℝ) → ℝ) (hHc : Continuous H)
      (D : ℝ) (hHb : ∀ w, ‖H w‖ ≤ D)
      (S : Finset ι) (p : ι → MvPolynomial ι ℝ) (t : ℝ) :
      R M H (∑ j ∈ S, p j) t = ∑ j ∈ S, R M H (p j) t := by
    simp only [R, V, map_sum, Finset.sum_mul]
    exact integral_finsetSum S fun j _ => hRi M H hHc D hHb (p j) t
  have hRsumA (M : Measure C(ℝ≥0, ι → ℝ)) [IsFiniteMeasure M]
      (H : C(ℝ≥0, ι → ℝ) → ℝ) (hHc : Continuous H)
      (D : ℝ) (hHb : ∀ w, ‖H w‖ ≤ D)
      (S : Finset (ι →₀ ℕ)) (p : (ι →₀ ℕ) → MvPolynomial ι ℝ) (t : ℝ) :
      R M H (∑ j ∈ S, p j) t = ∑ j ∈ S, R M H (p j) t := by
    simp only [R, V, map_sum, Finset.sum_mul]
    exact integral_finsetSum S fun j _ => hRi M H hHc D hHb (p j) t
  have hDynkin (M : Measure C(ℝ≥0, ι → ℝ)) [IsProbabilityMeasure M]
      (hMc : ∀ᵐ w ∂M, ∀ t : ℝ≥0, w t ∈ cube ι)
      (p : MvPolynomial ι ℝ) (s t : ℝ≥0) (hst : s ≤ t)
      (k : ℕ) (r : Fin k → ℝ≥0) (h : (Fin k → ι → ℝ) →ᵇ ℝ)
      (hm : (∫ w, (MvPolynomial.eval (w t) p - MvPolynomial.eval (w s) p -
          ∫ u in (s : ℝ)..t, MvPolynomial.eval (w u.toNNReal)
            (simplexDiffusionOp b p)) * h (fun j => w (r j)) ∂M) = 0) :
      R M (fun w => h (fun j => w (r j))) p t =
        R M (fun w => h (fun j => w (r j))) p s +
          ∫ u in (s : ℝ)..t,
            R M (fun w => h (fun j => w (r j))) (simplexDiffusionOp b p) u := by
    let H : C(ℝ≥0, ι → ℝ) → ℝ := fun w => h (fun j => w (r j))
    have hHc : Continuous H := h.continuous.comp
      (continuous_pi fun j => continuous_eval_const (r j))
    have hHb : ∀ w, ‖H w‖ ≤ ‖h‖ := fun w => h.norm_coe_le_norm _
    let A := simplexDiffusionOp b p
    obtain ⟨C, hC⟩ := hVb A
    have hFc : Continuous (fun z : C(ℝ≥0, ι → ℝ) × ℝ => V A (z.1 z.2.toNNReal)) :=
      (hVc A).comp (continuous_eval.comp
        (continuous_fst.prodMk (continuous_real_toNNReal.comp continuous_snd)))
    have hIc : Continuous fun w : C(ℝ≥0, ι → ℝ) =>
        ∫ u in (s : ℝ)..t, V A (w u.toNNReal) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hFc _ _
    have hIi : Integrable (fun w => (∫ u in (s : ℝ)..t,
        V A (w u.toNNReal)) * H w) M := by
      refine Integrable.of_bound (C := (C * |(t : ℝ) - s|) * ‖h‖)
        (hIc.mul hHc).aestronglyMeasurable (Eventually.of_forall fun w => ?_)
      rw [norm_mul]
      exact mul_le_mul
        (intervalIntegral.norm_integral_le_of_norm_le_const (fun u _ => hC _))
        (hHb w) (norm_nonneg _) (mul_nonneg
          ((norm_nonneg _).trans (hC 0)) (abs_nonneg _))
    have hae : ∀ᵐ w ∂M,
        (MvPolynomial.eval (w t) p - MvPolynomial.eval (w s) p -
          ∫ u in (s : ℝ)..t, MvPolynomial.eval (w u.toNNReal) A) * H w =
        V p (w t) * H w - V p (w s) * H w -
          (∫ u in (s : ℝ)..t, V A (w u.toNNReal)) * H w := by
      filter_upwards [hMc] with w hw
      have he : ∀ v, clampVec (w v) = w v := fun v => clampVec_of_mem (hw v)
      simp only [V, he]
      ring
    rw [integral_congr_ae hae] at hm
    have hit := hRi M H hHc ‖h‖ hHb p t
    have his := hRi M H hHc ‖h‖ hHb p s
    simp only [Real.toNNReal_coe] at hit his
    rw [integral_sub
        (f := fun w => V p (w t) * H w - V p (w s) * H w)
        (g := fun w => (∫ u in (s : ℝ)..t, V A (w u.toNNReal)) * H w)
        (hit.sub his) hIi,
      integral_sub (f := fun w => V p (w t) * H w)
        (g := fun w => V p (w s) * H w) hit his] at hm
    have hswap : (∫ w, (∫ u in (s : ℝ)..t, V A (w u.toNNReal)) * H w ∂M) =
        ∫ u in (s : ℝ)..t, R M H A u := by
      simp_rw [← intervalIntegral.integral_mul_const,
        intervalIntegral.integral_of_le (show (s : ℝ) ≤ t from hst)]
      exact integral_integral_swap (by
        refine Integrable.of_bound (C := C * ‖h‖)
          ((hFc.mul (hHc.comp continuous_fst)).aestronglyMeasurable)
          (Eventually.of_forall ?_)
        rintro ⟨w, u⟩
        simp only [Function.uncurry_apply_pair, Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (by simpa [Real.norm_eq_abs] using hC (w u.toNNReal))
          (by simpa [Real.norm_eq_abs] using hHb w) (abs_nonneg _)
          ((norm_nonneg _).trans (hC 0)))
    rw [hswap] at hm
    change R M H p t = R M H p s + ∫ u in (s : ℝ)..t, R M H A u
    simpa only [R, Real.toNNReal_coe] using (show
      (∫ w, V p (w t) * H w ∂M) = (∫ w, V p (w s) * H w ∂M) +
        ∫ u in (s : ℝ)..t, R M H A u from by linarith)
  have hOp (a : ι →₀ ℕ) :
      simplexDiffusionOp b (monomial a (1 : ℝ)) =
        (∑ i, C ((a i * (a i - 1) : ℕ) : ℝ) * monomial (a - Finsupp.single i 1) 1) -
        C ((a.sum (fun _ n => n) * (a.sum (fun _ n => n) - 1) : ℕ) : ℝ) * monomial a 1 +
        ∑ i, C (a i : ℝ) * ∑ beta ∈ (b i).support,
          C ((b i).coeff beta) * monomial (a - Finsupp.single i 1 + beta) 1 := by
    classical
    let M : MvPolynomial ι ℝ := monomial a 1
    let k : ℕ := a.sum (fun _ n => n)
    have hk : ∑ i, a i = k := (Finsupp.sum_fintype a (fun _ n => n) (by simp)).symm
    have hE : (∑ i, X i * pderiv i M) = C (k : ℝ) * M := by
      dsimp [M]
      simp_rw [X_mul_pderiv_monomial]
      rw [sum_nsmul_assoc, hk]
      simp only [nsmul_eq_mul, C_eq_coe_nat]
    have hEd (i : ι) : pderiv i M + ∑ j, X j * pderiv i (pderiv j M) =
        C (k : ℝ) * pderiv i M := by
      have he := congrArg (fun p => pderiv i p) hE
      simpa only [map_sum, pderiv_mul, pderiv_C_mul, pderiv_X, Pi.single_apply,
        ite_mul, one_mul, zero_mul, pderiv_C, zero_add, sum_add_distrib,
        sum_ite_eq', Finset.mem_univ, ite_true] using he
    have hHi (i : ι) : (∑ j, X i * X j * pderiv i (pderiv j M)) =
        C (k : ℝ) * (X i * pderiv i M) - X i * pderiv i M := by
      simp_rw [mul_assoc]
      rw [← mul_sum]
      linear_combination X i * hEd i
    have hK : C ((k * (k - 1) : ℕ) : ℝ) =
        C (k : ℝ) * C (k : ℝ) - (C (k : ℝ) : MvPolynomial ι ℝ) := by
      cases k with
      | zero => simp
      | succ n => simp only [Nat.succ_sub_one, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
          map_mul, map_add, map_one]; ring
    have hH : (∑ i, ∑ j, X i * X j * pderiv i (pderiv j M)) =
        C ((k * (k - 1) : ℕ) : ℝ) * M := by
      simp_rw [hHi]
      rw [sum_sub_distrib, ← mul_sum, hE, hK]
      ring
    have hD (i : ι) : X i * pderiv i (pderiv i M) =
        C ((a i * (a i - 1) : ℕ) : ℝ) * monomial (a - Finsupp.single i 1) 1 := by
      dsimp [M]
      rw [pderiv_monomial, X_mul_pderiv_monomial]
      simp only [Finsupp.tsub_apply, Finsupp.single_eq_same, smul_monomial, nsmul_eq_mul,
        C_mul_monomial, Nat.cast_mul, one_mul, mul_one]
      congr 1
      ring
    have hB (i : ι) : b i * pderiv i M =
        C (a i : ℝ) * ∑ beta ∈ (b i).support,
          C ((b i).coeff beta) * monomial (a - Finsupp.single i 1 + beta) 1 := by
      dsimp [M]
      rw [pderiv_monomial]
      conv_lhs => rw [(b i).as_sum]
      simp only [sum_mul, mul_sum, monomial_mul_monomial, C_mul_monomial, one_mul, mul_one]
      apply sum_congr rfl
      intro beta _
      rw [add_comm]
      congr 1
      ring
    change simplexDiffusionOp b M = _ - C ((k * (k - 1) : ℕ) : ℝ) * M + _
    unfold Rhone.Diffusion.simplexDiffusionOp
    simp only [mul_sub, sub_mul, sum_sub_distrib]
    have hdiag : (∑ i, ∑ j, X i * C (if i = j then 1 else 0) * pderiv i (pderiv j M)) =
        ∑ i, X i * pderiv i (pderiv i M) := by
      apply sum_congr rfl
      intro i _
      simp [apply_ite, ite_mul]
    rw [hdiag, hH]
    simp_rw [hD, hB]
  let m : (ι →₀ ℕ) → MvPolynomial ι ℝ := fun alpha => monomial alpha 1
  have hm (alpha : ι →₀ ℕ) (x : ι → ℝ) :
      V (m alpha) x = ∏ i, clampUnit (x i) ^ alpha i := by
    simp only [V, m, eval_monomial, one_mul, clampVec]
    exact Finsupp.prod_fintype _ _ (by simp)
  have hmb (alpha : ι →₀ ℕ) (x : ι → ℝ) : ‖V (m alpha) x‖ ≤ 1 := by
    rw [hm, Real.norm_eq_abs, abs_of_nonneg]
    · exact Finset.prod_le_one₀ (fun i _ => pow_nonneg (clampUnit_mem _).1 _)
        (fun i _ => pow_le_one₀ (clampUnit_mem _).1 (clampUnit_mem _).2)
    · exact Finset.prod_nonneg fun i _ => pow_nonneg (clampUnit_mem _).1 _
  let L : ((ι →₀ ℕ) → ℝ) → (ι →₀ ℕ) → ℝ := fun z alpha =>
    (∑ i, ((alpha i * (alpha i - 1) : ℕ) : ℝ) * z (alpha - Finsupp.single i 1)) -
      (((alpha.sum (fun _ k => k)) *
        ((alpha.sum (fun _ k => k)) - 1) : ℕ) : ℝ) * z alpha +
      ∑ i, (alpha i : ℝ) * ∑ beta ∈ (b i).support,
        (b i).coeff beta * z (alpha - Finsupp.single i 1 + beta)
  have hLsub (z z' : (ι →₀ ℕ) → ℝ) (alpha : ι →₀ ℕ) :
      L (fun beta => z beta - z' beta) alpha = L z alpha - L z' alpha := by
    simp only [L, mul_sub, Finset.sum_sub_distrib]
    ring
  have hRop (M : Measure C(ℝ≥0, ι → ℝ)) [IsFiniteMeasure M]
      (H : C(ℝ≥0, ι → ℝ) → ℝ) (hHc : Continuous H)
      (D : ℝ) (hHb : ∀ w, ‖H w‖ ≤ D) (alpha : ι →₀ ℕ) (t : ℝ) :
      R M H (simplexDiffusionOp b (m alpha)) t =
        L (fun beta => R M H (m beta) t) alpha := by
    rw [hOp alpha]
    simp only [hRadd M H hHc D hHb, hRsub M H hHc D hHb,
      hRsumI M H hHc D hHb, hRsumA M H hHc D hHb, hRmul, L, m]
  have hprop (s : ℝ≥0) (k : ℕ) (r : Fin k → ℝ≥0) (hr : ∀ j, r j ≤ s)
      (h : (Fin k → ι → ℝ) →ᵇ ℝ)
      (hbase : ∀ alpha : ι →₀ ℕ,
        R P (fun w => h (fun j => w (r j))) (m alpha) s =
          R Q (fun w => h (fun j => w (r j))) (m alpha) s) :
      ∀ alpha : ι →₀ ℕ, ∀ t : ℝ, (s : ℝ) ≤ t →
        R P (fun w => h (fun j => w (r j))) (m alpha) t =
          R Q (fun w => h (fun j => w (r j))) (m alpha) t := by
    let H : C(ℝ≥0, ι → ℝ) → ℝ := fun w => h (fun j => w (r j))
    have hHc : Continuous H := h.continuous.comp
      (continuous_pi fun j => continuous_eval_const (r j))
    have hHb : ∀ w, ‖H w‖ ≤ ‖h‖ := fun w => h.norm_coe_le_norm _
    let f : (ι →₀ ℕ) → ℝ → ℝ := fun alpha u =>
      R P H (m alpha) ((s : ℝ) + u) - R Q H (m alpha) ((s : ℝ) + u)
    have hfc (alpha : ι →₀ ℕ) : Continuous (f alpha) :=
      ((hRc P H hHc ‖h‖ hHb (m alpha)).comp
        (continuous_const.add continuous_id)).sub
      ((hRc Q H hHc ‖h‖ hHb (m alpha)).comp
        (continuous_const.add continuous_id))
    have hfzero (alpha : ι →₀ ℕ) : f alpha 0 = 0 := by
      dsimp only [f]
      rw [add_zero]
      exact sub_eq_zero.mpr (hbase alpha)
    have hbound (alpha : ι →₀ ℕ) (u : ℝ) (_hu : 0 ≤ u) :
        |f alpha u| ≤ 2 * ‖h‖ := by
      have hB (M : Measure C(ℝ≥0, ι → ℝ)) [IsProbabilityMeasure M] :
          |R M H (m alpha) ((s : ℝ) + u)| ≤ ‖h‖ := by
        have hb := norm_integral_le_of_norm_le_const (μ := M) (C := ‖h‖)
          (f := fun w => V (m alpha) (w (((s : ℝ) + u).toNNReal)) * H w)
          (Eventually.of_forall fun w => by
            rw [norm_mul]
            exact (mul_le_mul (hmb alpha _) (hHb w) (norm_nonneg _) zero_le_one).trans_eq
              (one_mul ‖h‖))
        simpa only [R, Real.norm_eq_abs, probReal_univ, mul_one] using hb
      have ha := hB P
      have hb := hB Q
      have ht := norm_sub_le (R P H (m alpha) ((s : ℝ) + u))
        (R Q H (m alpha) ((s : ℝ) + u))
      rw [Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs] at ht
      dsimp only [f]
      linarith
    have hD (M : Measure C(ℝ≥0, ι → ℝ)) [IsProbabilityMeasure M]
        (hMc : ∀ᵐ w ∂M, ∀ t : ℝ≥0, w t ∈ cube ι)
        (hMart : ∀ (p : MvPolynomial ι ℝ) (v : ℝ≥0), s ≤ v →
          (∫ w, (MvPolynomial.eval (w v) p - MvPolynomial.eval (w s) p -
            ∫ u in (s : ℝ)..v, MvPolynomial.eval (w u.toNNReal)
              (simplexDiffusionOp b p)) * H w ∂M) = 0)
        (alpha : ι →₀ ℕ) (u : ℝ) (hu : 0 < u) :
        HasDerivAt (fun z => R M H (m alpha) ((s : ℝ) + z))
          (L (fun beta => R M H (m beta) ((s : ℝ) + u)) alpha) u := by
      let G : ℝ → ℝ := fun z => R M H (simplexDiffusionOp b (m alpha)) ((s : ℝ) + z)
      have hGc : Continuous G := (hRc M H hHc ‖h‖ hHb
        (simplexDiffusionOp b (m alpha))).comp (continuous_const.add continuous_id)
      have hd := ((hGc.integral_hasStrictDerivAt 0 u).hasDerivAt).const_add
        (R M H (m alpha) s)
      have he : (fun z => R M H (m alpha) s + ∫ v in (0 : ℝ)..z, G v) =ᶠ[𝓝 u]
          (fun z => R M H (m alpha) ((s : ℝ) + z)) := by
        filter_upwards [eventually_gt_nhds hu] with z hz
        have hsz : (s : ℝ) ≤ (s : ℝ) + z := by linarith
        have ht0 : 0 ≤ (s : ℝ) + z := le_trans s.2 hsz
        let v : ℝ≥0 := ((s : ℝ) + z).toNNReal
        have hv : (v : ℝ) = (s : ℝ) + z := Real.coe_toNNReal _ ht0
        have hsv : s ≤ v := by
          rw [← NNReal.coe_le_coe, hv]
          exact hsz
        have heq := hDynkin M hMc (m alpha) s v hsv k r h (hMart _ v hsv)
        rw [hv] at heq
        rw [heq]
        congr 1
        simpa only [G, add_zero] using
          (intervalIntegral.integral_comp_add_left
            (R M H (simplexDiffusionOp b (m alpha)))
            (a := (0 : ℝ)) (b := z) (s : ℝ))
      simpa only [G, hRop M H hHc ‖h‖ hHb] using
        hd.congr_of_eventuallyEq he.symm
    have hdf (alpha : ι →₀ ℕ) (u : ℝ) (hu : 0 < u) :
        HasDerivAt (f alpha) (L (fun beta => f beta u) alpha) u := by
      have hp := hD P hPc (fun p v hsv => hP.2.2 p s v hsv k r hr h) alpha u hu
      have hq := hD Q hQc (fun p v hsv => hQ.2.2 p s v hsv k r hr h) alpha u hu
      convert hp.sub hq using 1
      simpa only [f] using hLsub
        (fun beta => R P H (m beta) ((s : ℝ) + u))
        (fun beta => R Q H (m beta) ((s : ℝ) + u)) alpha
    have heq := simplexPolynomialMomentSystem_eq_zero b f hfc hfzero
      (2 * ‖h‖) hbound (by simpa only [L] using hdf)
    intro alpha t ht
    have hz := heq alpha (t - s) (sub_nonneg.mpr ht)
    have het : (s : ℝ) + (t - s) = t := by ring
    exact sub_eq_zero.mp (by simpa only [f, het] using hz)
  have hpath : ∀ (I : Finset ℝ≥0) (e : ℝ≥0 → ι → ℕ),
      (∫ w, ∏ t ∈ I, ∏ i, clampUnit (w t i) ^ e t i ∂P) =
        ∫ w, ∏ t ∈ I, ∏ i, clampUnit (w t i) ^ e t i ∂Q := by
    intro I e
    induction I using Finset.induction_on_max generalizing e with
    | empty => simp
    | insert a S hlt ih =>
      have haS : a ∉ S := fun h => lt_irrefl a (hlt a h)
      let s : ℝ≥0 := if hS : S.Nonempty then S.max' hS else 0
      have hS : ∀ t ∈ S, t ≤ s := by
        intro t ht
        have hn : S.Nonempty := ⟨t, ht⟩
        simp only [s, hn, ↓reduceDIte]
        exact S.le_max' t ht
      have hsa : s ≤ a := by
        by_cases hn : S.Nonempty
        · simp only [s, hn, ↓reduceDIte]
          exact (hlt _ (S.max'_mem hn)).le
        · simp only [s, hn, ↓reduceDIte]
          exact zero_le
      let k := S.card
      let r : Fin k → ℝ≥0 := fun j => (S.equivFin.symm j : ℝ≥0)
      let H : C(ℝ≥0, ι → ℝ) → ℝ :=
        fun w => ∏ t ∈ S, ∏ i, clampUnit (w t i) ^ e t i
      let Hf : (Fin k → ι → ℝ) → ℝ :=
        fun v => ∏ j, ∏ i, clampUnit (v j i) ^ e (r j) i
      have hHfc : Continuous Hf := by
        exact continuous_finsetProd _ fun j _ => continuous_finsetProd _ fun i _ =>
          (continuous_clampUnit.comp
            ((continuous_apply i).comp (continuous_apply j))).pow _
      have hHfb : ∀ v, ‖Hf v‖ ≤ 1 := by
        intro v
        rw [Real.norm_eq_abs, abs_of_nonneg]
        · exact Finset.prod_le_one₀
            (fun j _ => Finset.prod_nonneg fun i _ => pow_nonneg (clampUnit_mem _).1 _)
            (fun j _ => Finset.prod_le_one₀
              (fun i _ => pow_nonneg (clampUnit_mem _).1 _)
              (fun i _ => pow_le_one₀ (clampUnit_mem _).1 (clampUnit_mem _).2))
        · exact Finset.prod_nonneg fun j _ =>
            Finset.prod_nonneg fun i _ => pow_nonneg (clampUnit_mem _).1 _
      let h : (Fin k → ι → ℝ) →ᵇ ℝ :=
        BoundedContinuousFunction.ofNormedAddCommGroup Hf hHfc 1 hHfb
      have hH : ∀ w : C(ℝ≥0, ι → ℝ), h (fun j => w (r j)) = H w := by
        intro w
        change (∏ j, ∏ i, clampUnit (w (r j) i) ^ e (r j) i) =
          ∏ t ∈ S, ∏ i, clampUnit (w t i) ^ e t i
        rw [← Finset.prod_coe_sort S]
        exact Equiv.prod_comp S.equivFin.symm
          (fun t : S => ∏ i, clampUnit (w t i) ^ e t i)
      have hbase : ∀ alpha : ι →₀ ℕ, R P H (m alpha) s = R Q H (m alpha) s := by
        intro alpha
        by_cases hn : S.Nonempty
        · have hsS : s ∈ S := by
            simp only [s, hn, ↓reduceDIte]
            exact S.max'_mem hn
          let e' : ℝ≥0 → ι → ℕ := e + Pi.single s (fun i => alpha i)
          have heq (M : Measure C(ℝ≥0, ι → ℝ)) :
              R M H (m alpha) s =
                ∫ w, ∏ t ∈ S, ∏ i, clampUnit (w t i) ^ e' t i ∂M := by
            simp only [R, Real.toNNReal_coe, hm]
            refine integral_congr_ae (Eventually.of_forall fun w => ?_)
            have hsingle :
                (∏ t ∈ S, ∏ i, clampUnit (w t i) ^
                  (Pi.single s (fun i => alpha i) : ℝ≥0 → ι → ℕ) t i) =
                  ∏ i, clampUnit (w s i) ^ alpha i := by
              rw [Finset.prod_eq_single_of_mem s hsS]
              · simp
              · intro t _ hts
                simp [hts]
            simp only [e', Pi.add_apply, pow_add, Finset.prod_mul_distrib, hsingle, H]
            ring
          rw [heq, heq, ih]
        · have hSe : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hn
          have hs0 : s = 0 := by simp only [s, hn, ↓reduceDIte]
          simp only [R, H, hSe, Finset.prod_empty, mul_one, hs0, NNReal.coe_zero,
            Real.toNNReal_zero]
          have he := congrArg (fun M : Measure (ι → ℝ) => ∫ x, V (m alpha) x ∂M) hInit
          rw [integral_map (continuous_eval_const 0).aemeasurable
              (hVc (m alpha)).aestronglyMeasurable,
            integral_map (continuous_eval_const 0).aemeasurable
              (hVc (m alpha)).aestronglyMeasurable] at he
          exact he
      have hall := hprop s k r (fun j => hS _ (S.equivFin.symm j).2) h
        (fun alpha => by simpa only [hH] using hbase alpha)
      let alpha : ι →₀ ℕ := Finsupp.equivFunOnFinite.symm (e a)
      have haeq : ∀ i, alpha i = e a i := fun i => congrFun
        (Finsupp.equivFunOnFinite.apply_symm_apply (e a)) i
      have hrw (M : Measure C(ℝ≥0, ι → ℝ)) :
          (∫ w, ∏ t ∈ insert a S, ∏ i, clampUnit (w t i) ^ e t i ∂M) =
            R M (fun w => h (fun j => w (r j))) (m alpha) a := by
        simp only [R, Real.toNNReal_coe, hm, haeq, hH, H, Finset.prod_insert haS]
      rw [hrw, hrw]
      exact hall alpha a (by exact_mod_cast hsa)
  exact eq_of_vectorPathMonomial_eq hPc hQc hpath

end Rhone.Diffusion
