/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Rhone.Diffusion.TwoLocus.LDFluctuations
public import Rhone.Diffusion.TwoLocus.LDRecombinationBound

/-! # Sharp recombination scale of actual linkage disequilibrium variance. -/

@[expose] public section
namespace Rhone.Diffusion
open MeasureTheory MvPolynomial Filter Topology Set Finset NormedSpace
open scoped NNReal BoundedContinuousFunction Matrix

/--
Source: durrett2008, Thm 8.9,
eq. (8.9), pp. 326–327. -/
theorem twoLocus_scaled_ld_secondMoment_error_bound
    {rho : ℝ} (hRho : 8 ≤ rho) {piA piB : Fin 2 → ℝ} (i0 : Fin 2)
    {z0 : gameteSimplex 2 2} {P : Measure C(ℝ≥0, Fin 2 × Fin 2 → ℝ)}
    (hP : (IsProbabilityMeasure P ∧
      (∀ᵐ w ∂P, w 0 = (z0 : Fin 2 × Fin 2 → ℝ)) ∧
      (∀ᵐ w ∂P, ∀ u : ℝ≥0, w u ∈ gameteSimplex 2 2) ∧
      (∀ f : MvPolynomial (Fin 2 × Fin 2) ℝ,
        ∀ s t : ℝ≥0, s ≤ t →
        ∀ (k : ℕ) (r : Fin k → ℝ≥0), (∀ l, r l ≤ s) →
        ∀ h : (Fin k → Fin 2 × Fin 2 → ℝ) →ᵇ ℝ,
          (∫ w, (MvPolynomial.eval (w t) f - MvPolynomial.eval (w s) f -
            ∫ u in (s : ℝ)..t, MvPolynomial.eval (w u.toNNReal)
              (twoLocusGenerator 0 0 rho piA piB i0 0 f)) *
              h (fun l => w (r l)) ∂P) = 0))) (t : ℝ≥0) :
    let D : (Fin 2 × Fin 2 → ℝ) → ℝ := fun z =>
      z (0, 0) - (∑ b, z (0, b)) * (∑ a, z (a, 0))
    let U : (Fin 2 × Fin 2 → ℝ) → ℝ := fun z =>
      (∑ b, z (0, b)) * (1 - ∑ b, z (0, b)) *
        (∑ a, z (a, 0)) * (1 - ∑ a, z (a, 0))
    Integrable (fun w => D (w t) ^ 2) P ∧
      |rho * (∫ w, D (w t) ^ 2 ∂P) -
          Real.exp (-4 * (t : ℝ)) * U (z0 : Fin 2 × Fin 2 → ℝ)| ≤
        (((rho + 17) / 16) * Real.exp (-(6 + 2 * rho) * (t : ℝ)) +
          Real.exp (-(10 + rho) * (t : ℝ)) +
          17 / (8 * (6 + 2 * rho)) + 2 / (10 + rho) + 5 / (4 * (6 + rho))) := by
  classical
  let G := Fin 2 × Fin 2
  let E := C(ℝ≥0, G → ℝ)
  let D : (G → ℝ) → ℝ := fun z => z (0, 0) - (∑ b, z (0, b)) * (∑ a, z (a, 0))
  let U : (G → ℝ) → ℝ := fun z => (∑ b, z (0, b)) * (1 - ∑ b, z (0, b)) *
    (∑ a, z (a, 0)) * (1 - ∑ a, z (a, 0))
  have : IsProbabilityMeasure P := hP.1
  generalize hfeq : twoLocusLDFluctuationPolynomial = f
  generalize hMeq : twoLocusLDFluctuationMatrix rho = M
  have h0 (z : G → ℝ) : MvPolynomial.eval z (f 0) = U z := by
    rw [← hfeq]
    norm_num [twoLocusLDFluctuationPolynomial, margA, margB, U]
  have h1 (z : G → ℝ) : MvPolynomial.eval z (f 1) =
      D z * (1 - 2 * ∑ b, z (0, b)) * (1 - 2 * ∑ a, z (a, 0)) := by
    rw [← hfeq]
    norm_num [twoLocusLDFluctuationPolynomial, margA, margB, D]
  have h2 (z : G → ℝ) : MvPolynomial.eval z (f 2) = D z ^ 2 := by
    rw [← hfeq]
    norm_num [twoLocusLDFluctuationPolynomial, margA, margB, D]
  have hgeom (z : G → ℝ) (hz : z ∈ gameteSimplex 2 2) :
      (0 ≤ MvPolynomial.eval z (f 0) ∧ MvPolynomial.eval z (f 0) ≤ (1 / 16 : ℝ)) ∧
      |MvPolynomial.eval z (f 1)| ≤ (1 / 4 : ℝ) ∧
      (0 ≤ MvPolynomial.eval z (f 2) ∧ MvPolynomial.eval z (f 2) ≤ (1 / 16 : ℝ)) := by
    have hsum : z (0, 0) + z (0, 1) + z (1, 0) + z (1, 1) = 1 := by
      simpa only [Fintype.sum_prod_type, Fin.sum_univ_two, add_assoc] using hz.2
    have h00 := hz.1 (0, 0)
    have h01 := hz.1 (0, 1)
    have h10 := hz.1 (1, 0)
    have h11 := hz.1 (1, 1)
    let x : ℝ := z (0, 0) + z (0, 1)
    let y : ℝ := z (0, 0) + z (1, 0)
    have hx : x ∈ Icc (0 : ℝ) 1 := by dsimp [x]; constructor <;> linarith
    have hy : y ∈ Icc (0 : ℝ) 1 := by dsimp [y]; constructor <;> linarith
    have hdet : D z = z (0, 0) * z (1, 1) - z (0, 1) * z (1, 0) := by
      have hh : z (1, 1) = 1 - z (0, 0) - z (0, 1) - z (1, 0) := by linarith
      dsimp [D]
      simp only [Fin.sum_univ_two]
      rw [hh]
      ring
    have hp1 : z (0, 0) * z (1, 1) ≤ (1 / 4 : ℝ) := by
      have hh : 0 ≤ (1 - (z (0, 0) + z (1, 1))) *
          (1 + (z (0, 0) + z (1, 1))) := mul_nonneg (by linarith) (by linarith)
      nlinarith [sq_nonneg (z (0, 0) - z (1, 1))]
    have hp2 : z (0, 1) * z (1, 0) ≤ (1 / 4 : ℝ) := by
      have hh : 0 ≤ (1 - (z (0, 1) + z (1, 0))) *
          (1 + (z (0, 1) + z (1, 0))) := mul_nonneg (by linarith) (by linarith)
      nlinarith [sq_nonneg (z (0, 1) - z (1, 0))]
    have hD : |D z| ≤ (1 / 4 : ℝ) := by
      rw [hdet, abs_le]
      constructor <;> nlinarith [mul_nonneg h00 h11, mul_nonneg h01 h10]
    have hux : 0 ≤ x * (1 - x) := mul_nonneg hx.1 (sub_nonneg.mpr hx.2)
    have huy : 0 ≤ y * (1 - y) := mul_nonneg hy.1 (sub_nonneg.mpr hy.2)
    have hux' : x * (1 - x) ≤ (1 / 4 : ℝ) := by nlinarith [sq_nonneg (x - 1 / 2)]
    have huy' : y * (1 - y) ≤ (1 / 4 : ℝ) := by nlinarith [sq_nonneg (y - 1 / 2)]
    have hu0 : 0 ≤ U z := by
      have hh := mul_nonneg hux huy
      dsimp [U, x, y] at *
      simp only [Fin.sum_univ_two]
      nlinarith
    have hu1 : U z ≤ (1 / 16 : ℝ) := by
      have hh := mul_le_mul hux' huy' huy (by norm_num : 0 ≤ (1 / 4 : ℝ))
      dsimp [U, x, y] at *
      simp only [Fin.sum_univ_two]
      nlinarith
    have hfx : |1 - 2 * x| ≤ 1 := abs_le.mpr ⟨by linarith [hx.2], by linarith [hx.1]⟩
    have hfy : |1 - 2 * y| ≤ 1 := abs_le.mpr ⟨by linarith [hy.2], by linarith [hy.1]⟩
    have hv : |D z * (1 - 2 * x) * (1 - 2 * y)| ≤ (1 / 4 : ℝ) := by
      rw [abs_mul, abs_mul]
      have hh := mul_le_mul (mul_le_mul hD hfx (abs_nonneg _) (by norm_num)) hfy
        (abs_nonneg _) (by norm_num : 0 ≤ (1 / 4 : ℝ) * 1)
      simpa only [mul_one] using hh
    have hq : D z ^ 2 ≤ (1 / 16 : ℝ) := by
      have hh := (sq_le_sq₀ (abs_nonneg (D z)) (by norm_num : 0 ≤ (1 / 4 : ℝ))).mpr hD
      nlinarith [sq_abs (D z)]
    refine ⟨⟨by simpa only [h0] using hu0, by simpa only [h0] using hu1⟩, ?_, ?_⟩
    · simpa only [h1, Fin.sum_univ_two, x, y] using hv
    · simpa only [h2] using And.intro (sq_nonneg (D z)) hq
  have hInt (a : Fin 3) (s : ℝ≥0) : Integrable (fun w : E =>
      MvPolynomial.eval (w s) (f a)) P := by
    obtain ⟨B, hB⟩ := isCompact_gameteSimplex.exists_bound_of_continuousOn
      (MvPolynomial.continuous_eval (f a)).continuousOn
    apply Integrable.of_bound
      ((MvPolynomial.continuous_eval (f a)).comp (continuous_eval_const s)).aestronglyMeasurable
      |B|
    filter_upwards [hP.2.2.1] with w hw
    exact (hB _ (hw s)).trans (le_abs_self B)
  let m0 : Fin 3 → ℝ := fun a => MvPolynomial.eval (z0 : G → ℝ) (f a)
  let m : ℝ → Fin 3 → ℝ := fun s => exp (s • M) *ᵥ m0
  have hm0 : m 0 = m0 := by simp [m]
  have hActual (s : ℝ≥0) (a : Fin 3) : m s a =
      ∫ w : E, MvPolynomial.eval (w s) (f a) ∂P := by
    have hs := twoLocus_ld_fluctuation_history_evolution (by linarith : 0 ≤ rho) i0 hP
      0 s (by positivity) 0 Fin.elim0 (fun l => l.elim0)
      (BoundedContinuousFunction.const _ 1)
    have hstart : (fun a : Fin 3 => ∫ w : E,
        MvPolynomial.eval (w 0) (f a) ∂P) = m0 := by
      funext b
      have he : (fun w : E => MvPolynomial.eval (w 0) (f b)) =ᵐ[P]
          fun _ => MvPolynomial.eval (z0 : G → ℝ) (f b) := by
        filter_upwards [hP.2.1] with w hw
        rw [hw]
      rw [integral_congr_ae he]
      simp [m0]
    have hs' : (fun a : Fin 3 => ∫ w : E, MvPolynomial.eval (w s) (f a) ∂P) =
        exp ((s : ℝ) • M) *ᵥ m0 := by
      simp only [hfeq, hMeq, BoundedContinuousFunction.const_apply, mul_one,
        NNReal.coe_zero, sub_zero] at hs
      have hs'' : (fun a : Fin 3 => ∫ w : E, MvPolynomial.eval (w s) (f a) ∂P) =
          exp ((s : ℝ) • M) *ᵥ (fun a : Fin 3 =>
            ∫ w : E, MvPolynomial.eval (w 0) (f a) ∂P) := by convert! hs using 1
      rw [hstart] at hs''
      exact hs''
    exact (congrFun hs' a).symm
  have hExp (s : ℝ) (a b : Fin 3) :
      HasDerivAt (fun r : ℝ => (exp (r • M)) a b) ((M * exp (s • M)) a b) s := by
    open scoped Matrix.Norms.Operator in
    have hd := ((LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℝ a b)).hasFDerivAt
      (x := exp (s • M))).comp_hasDerivAt s (hasDerivAt_exp_smul_const' (𝕂 := ℝ) M s)
    convert! hd using 1
  have hmd (s : ℝ) : HasDerivAt m (M *ᵥ m s) s := by
    change HasDerivAt m (M *ᵥ ((exp (s • M)) *ᵥ m0)) s
    rw [Matrix.mulVec_mulVec]
    apply hasDerivAt_pi.mpr
    intro a
    have hd := HasDerivAt.fun_sum (u := Finset.univ)
      (fun b _ => (hExp s a b).mul_const (m0 b))
    simpa only [m, Matrix.mulVec, dotProduct] using hd
  let u : ℝ → ℝ := fun s => m s 0
  let v : ℝ → ℝ := fun s => m s 1
  let q : ℝ → ℝ := fun s => m s 2
  have hud (s : ℝ) : HasDerivAt u (-4 * u s + 2 * v s) s := by
    convert! hasDerivAt_pi.mp (hmd s) (0 : Fin 3) using 1
    rw [← hMeq]
    norm_num [twoLocusLDFluctuationMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, u, v]
  have hvd (s : ℝ) : HasDerivAt v (-(10 + rho) * v s + 8 * q s) s := by
    convert! hasDerivAt_pi.mp (hmd s) (1 : Fin 3) using 1
    rw [← hMeq]
    norm_num [twoLocusLDFluctuationMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, v, q]
  have hqd (s : ℝ) : HasDerivAt q (2 * u s + 2 * v s - (6 + 2 * rho) * q s) s := by
    convert! hasDerivAt_pi.mp (hmd s) (2 : Fin 3) using 1
    rw [← hMeq]
    norm_num [twoLocusLDFluctuationMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, u, v, q]
    ring
  have hBounds (s : ℝ) (hs : 0 ≤ s) :
      (0 ≤ u s ∧ u s ≤ (1 / 16 : ℝ)) ∧ |v s| ≤ (1 / 4 : ℝ) ∧
        (0 ≤ q s ∧ q s ≤ (1 / 16 : ℝ)) := by
    have hh (a : Fin 3) : m s a =
        ∫ w : E, MvPolynomial.eval (w s.toNNReal) (f a) ∂P := by
      convert! hActual s.toNNReal a using 1
      rw [Real.coe_toNNReal _ hs]
    have hge : ∀ᵐ w : E ∂P, (0 ≤ MvPolynomial.eval (w s.toNNReal) (f 0) ∧
        MvPolynomial.eval (w s.toNNReal) (f 0) ≤ (1 / 16 : ℝ)) ∧
        |MvPolynomial.eval (w s.toNNReal) (f 1)| ≤ (1 / 4 : ℝ) ∧
        (0 ≤ MvPolynomial.eval (w s.toNNReal) (f 2) ∧
          MvPolynomial.eval (w s.toNNReal) (f 2) ≤ (1 / 16 : ℝ)) := by
      filter_upwards [hP.2.2.1] with w hw
      exact hgeom _ (hw _)
    have hu0 : 0 ≤ u s := by
      rw [show u s = ∫ w : E, MvPolynomial.eval (w s.toNNReal) (f 0) ∂P from hh 0]
      exact integral_nonneg_of_ae (hge.mono fun _ hw => hw.1.1)
    have hu1 : u s ≤ (1 / 16 : ℝ) := by
      have hi := integral_mono_ae (hInt 0 s.toNNReal) (integrable_const (1 / 16 : ℝ))
        (hge.mono fun _ hw => hw.1.2)
      simpa only [← hh 0, integral_const, probReal_univ, smul_eq_mul, one_mul, u] using hi
    have hv : |v s| ≤ (1 / 4 : ℝ) := by
      rw [show v s = ∫ w : E, MvPolynomial.eval (w s.toNNReal) (f 1) ∂P from hh 1]
      exact (abs_integral_le_integral_abs).trans (by
        have hi := integral_mono_ae (hInt 1 s.toNNReal).abs (integrable_const (1 / 4 : ℝ))
          (hge.mono fun _ hw => hw.2.1)
        simpa using hi)
    have hq0 : 0 ≤ q s := by
      rw [show q s = ∫ w : E, MvPolynomial.eval (w s.toNNReal) (f 2) ∂P from hh 2]
      exact integral_nonneg_of_ae (hge.mono fun _ hw => hw.2.2.1)
    have hq1 : q s ≤ (1 / 16 : ℝ) := by
      have hi := integral_mono_ae (hInt 2 s.toNNReal) (integrable_const (1 / 16 : ℝ))
        (hge.mono fun _ hw => hw.2.2.2)
      simpa only [← hh 2, integral_const, probReal_univ, smul_eq_mul, one_mul, q] using hi
    exact ⟨⟨hu0, hu1⟩, hv, hq0, hq1⟩
  have hUpper (F F' : ℝ → ℝ) (k e B : ℝ) (hk : 0 < k) (he : 0 ≤ e)
      (hd : ∀ s, HasDerivAt F (F' s) s) (hi : F 0 ≤ B)
      (hb : ∀ s, 0 ≤ s → F' s ≤ -k * F s + e) (T : ℝ≥0) :
      F T ≤ B * Real.exp (-k * (T : ℝ)) + e / k := by
    have hc : Continuous F := continuous_iff_continuousAt.mpr fun s => (hd s).continuousAt
    have hg := le_gronwallBound_of_liminf_deriv_right_le
      (f := F) (f' := F') (δ := B) (K := -k) (ε := e)
      (a := 0) (b := (T : ℝ)) hc.continuousOn
      (fun s _ _ hr => (hd s).hasDerivWithinAt.liminf_right_slope_le hr) hi
      (fun s hs => hb s hs.1) (T : ℝ) ⟨T.coe_nonneg, le_rfl⟩
    rw [gronwallBound_of_K_ne_0 (neg_ne_zero.mpr hk.ne'), sub_zero] at hg
    have heq : B * Real.exp (-k * (T : ℝ)) +
        e / -k * (Real.exp (-k * (T : ℝ)) - 1) =
        B * Real.exp (-k * (T : ℝ)) + e / k * (1 - Real.exp (-k * (T : ℝ))) := by
      rw [div_neg]
      ring
    change F T ≤ B * Real.exp (-k * (T : ℝ)) +
      e / -k * (Real.exp (-k * (T : ℝ)) - 1) at hg
    rw [heq] at hg
    have hh : e / k * (1 - Real.exp (-k * (T : ℝ))) ≤ e / k :=
      mul_le_of_le_one_right (div_nonneg he hk.le) (sub_le_self _ (Real.exp_pos _).le)
    exact hg.trans (add_le_add (le_refl _) hh)
  have hScalar (F F' : ℝ → ℝ) (k e B : ℝ) (hk : 0 < k) (he : 0 ≤ e)
      (hd : ∀ s, HasDerivAt F (F' s) s) (hi : |F 0| ≤ B)
      (hb : ∀ s, 0 ≤ s → |F' s + k * F s| ≤ e) (T : ℝ≥0) :
      |F T| ≤ B * Real.exp (-k * (T : ℝ)) + e / k := by
    have hp := hUpper F F' k e B hk he hd ((le_abs_self _).trans hi)
      (fun s hs => by have hh := (abs_le.mp (hb s hs)).2; linarith) T
    have hn := hUpper (fun s => -F s) (fun s => -F' s) k e B hk he
      (fun s => (hd s).neg) ((neg_le_abs _).trans hi)
      (fun s hs => by have hh := (abs_le.mp (hb s hs)).1; linarith) T
    exact abs_le.mpr ⟨by linarith, hp⟩
  let nu : ℝ := 10 + rho
  let lam : ℝ := 6 + 2 * rho
  have hnu : 0 < nu := by dsimp [nu]; linarith
  have hlam : 0 < lam := by dsimp [lam]; linarith
  have hden : 0 < rho + 6 := by linarith
  have hV (T : ℝ≥0) : |v T| ≤ (1 / 4 : ℝ) * Real.exp (-nu * (T : ℝ)) + 1 / (2 * nu) := by
    have hh := hScalar v (fun s => -nu * v s + 8 * q s) nu (1 / 2) (1 / 4)
      hnu (by norm_num) (fun s => by simpa only [nu] using hvd s) (hBounds 0 le_rfl).2.1
      (fun s hs => by
        have hq := (hBounds s hs).2.2
        rw [show -nu * v s + 8 * q s + nu * v s = 8 * q s by ring]
        rw [abs_of_nonneg (mul_nonneg (by norm_num) hq.1)]
        linarith) T
    convert! hh using 1
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  let A : ℝ → ℝ := fun s => u s + 2 / (rho + 6) * v s
  have hAd (s : ℝ) : HasDerivAt A (-4 * A s + 16 / (rho + 6) * q s) s := by
    have hh := (hud s).add ((hvd s).const_mul (2 / (rho + 6)))
    convert! hh using 1
    dsimp [A]
    field_simp
    ring
  let W : ℝ → ℝ := fun s => A s - Real.exp (-4 * s) * A 0
  have hWd (s : ℝ) : HasDerivAt W (-4 * W s + 16 / (rho + 6) * q s) s := by
    have he := ((Real.hasDerivAt_exp (-4 * s)).comp s
      ((hasDerivAt_id s).const_mul (-4))).mul_const (A 0)
    convert! (hAd s).sub he using 1
    dsimp [W]
    ring
  have hW (T : ℝ≥0) : |W T| ≤ 1 / (4 * (rho + 6)) := by
    have hh := hScalar W (fun s => -4 * W s + 16 / (rho + 6) * q s)
      4 (1 / (rho + 6)) 0 (by norm_num) (by positivity) hWd
      (by simp [W]) (fun s hs => by
        have hq := (hBounds s hs).2.2
        rw [show -4 * W s + 16 / (rho + 6) * q s + 4 * W s =
          16 / (rho + 6) * q s by ring]
        rw [abs_of_nonneg (mul_nonneg (by positivity) hq.1)]
        have hh := mul_le_mul_of_nonneg_left hq.2
          (by positivity : 0 ≤ 16 / (rho + 6))
        convert! hh using 1
        field_simp) T
    convert! hh using 1
    simp only [zero_mul, zero_add, div_eq_mul_inv, mul_inv_rev]
    ring
  have hU (T : ℝ≥0) : |u T - Real.exp (-4 * (T : ℝ)) * u 0| ≤
      5 / (4 * (rho + 6)) := by
    have he0 : 0 ≤ Real.exp (-4 * (T : ℝ)) := (Real.exp_pos _).le
    have he1 : Real.exp (-4 * (T : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [T.coe_nonneg])
    have hv0 := (hBounds 0 le_rfl).2.1
    have hvT := (hBounds T T.coe_nonneg).2.1
    have hdiff : |v T - Real.exp (-4 * (T : ℝ)) * v 0| ≤ (1 / 2 : ℝ) := by
      calc
        _ ≤ |v T| + |Real.exp (-4 * (T : ℝ)) * v 0| := abs_sub _ _
        _ = |v T| + Real.exp (-4 * (T : ℝ)) * |v 0| := by
          rw [abs_mul, abs_of_nonneg he0]
        _ ≤ (1 / 4 : ℝ) + 1 * (1 / 4 : ℝ) :=
          add_le_add hvT (mul_le_mul he1 hv0 (abs_nonneg _) zero_le_one)
        _ = 1 / 2 := by norm_num
    have hid : u T - Real.exp (-4 * (T : ℝ)) * u 0 = W T -
        (2 / (rho + 6)) * (v T - Real.exp (-4 * (T : ℝ)) * v 0) := by
      dsimp [W, A]
      ring
    rw [hid]
    calc
      _ ≤ |W T| + |2 / (rho + 6) *
          (v T - Real.exp (-4 * (T : ℝ)) * v 0)| := abs_sub _ _
      _ = |W T| + 2 / (rho + 6) *
          |v T - Real.exp (-4 * (T : ℝ)) * v 0| := by
        rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 / (rho + 6))]
      _ ≤ 1 / (4 * (rho + 6)) + 2 / (rho + 6) * (1 / 2) :=
        add_le_add (hW T) (mul_le_mul_of_nonneg_left hdiff (by positivity))
      _ = 5 / (4 * (rho + 6)) := by field_simp; ring
  let c : ℝ := -2 * (rho - 1) / (rho - 4)
  have hc : |c| ≤ 4 := by
    have hd : 0 < rho - 4 := by linarith
    have hn : -2 * (rho - 1) ≤ 0 := by linarith
    have hc0 : c ≤ 0 := div_nonpos_of_nonpos_of_nonneg hn hd.le
    rw [abs_of_nonpos hc0]
    dsimp [c]
    rw [← neg_div]
    apply (div_le_iff₀ hd).mpr
    linarith
  let g : ℝ → ℝ := fun s => rho * q s - u s + c * v s
  have hgd (s : ℝ) : HasDerivAt g (-lam * g s - 2 * u s + 8 * c * q s) s := by
    have hh := (((hqd s).const_mul rho).sub (hud s)).add ((hvd s).const_mul c)
    convert! hh using 1
    dsimp [g, c, lam]
    field_simp [show rho - 4 ≠ 0 by linarith]
    ring
  have hg0 : |g 0| ≤ (rho + 17) / 16 := by
    have hb := hBounds 0 le_rfl
    have hu : |u 0| ≤ (1 / 16 : ℝ) := by rw [abs_of_nonneg hb.1.1]; exact hb.1.2
    have hq : |q 0| ≤ (1 / 16 : ℝ) := by rw [abs_of_nonneg hb.2.2.1]; exact hb.2.2.2
    calc
      _ ≤ |rho * q 0 - u 0| + |c * v 0| := abs_add_le _ _
      _ ≤ |rho * q 0| + |u 0| + |c * v 0| :=
        add_le_add (abs_sub _ _) (le_refl _)
      _ = rho * |q 0| + |u 0| + |c| * |v 0| := by
        rw [abs_mul, abs_mul, abs_of_nonneg (by linarith : 0 ≤ rho)]
      _ ≤ rho * (1 / 16 : ℝ) + 1 / 16 + 4 * (1 / 4 : ℝ) :=
        add_le_add (add_le_add (mul_le_mul_of_nonneg_left hq (by linarith)) hu)
          (mul_le_mul hc hb.2.1 (abs_nonneg _) (by norm_num))
      _ = (rho + 17) / 16 := by ring
  have hG (T : ℝ≥0) : |g T| ≤ ((rho + 17) / 16) * Real.exp (-lam * (T : ℝ)) +
      17 / (8 * lam) := by
    have hh := hScalar g (fun s => -lam * g s - 2 * u s + 8 * c * q s)
      lam (17 / 8) ((rho + 17) / 16) hlam (by norm_num) hgd hg0 (fun s hs => by
        have hb := hBounds s hs
        have hu : |u s| ≤ (1 / 16 : ℝ) := by rw [abs_of_nonneg hb.1.1]; exact hb.1.2
        have hq : |q s| ≤ (1 / 16 : ℝ) := by rw [abs_of_nonneg hb.2.2.1]; exact hb.2.2.2
        rw [show -lam * g s - 2 * u s + 8 * c * q s + lam * g s =
          -2 * u s + 8 * c * q s by ring]
        calc
          _ ≤ |-2 * u s| + |8 * c * q s| := abs_add_le _ _
          _ = 2 * |u s| + 8 * |c| * |q s| := by
            rw [abs_mul, abs_mul, abs_mul]
            norm_num
          _ ≤ 2 * (1 / 16 : ℝ) + 8 * 4 * (1 / 16 : ℝ) :=
            add_le_add (mul_le_mul_of_nonneg_left hu (by norm_num))
              (mul_le_mul (mul_le_mul_of_nonneg_left hc (by norm_num)) hq
                (abs_nonneg _) (by norm_num))
          _ = 17 / 8 := by norm_num) T
    convert! hh using 1
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  have hFinal : |rho * q t - Real.exp (-4 * (t : ℝ)) * u 0| ≤
      ((rho + 17) / 16) * Real.exp (-lam * (t : ℝ)) + Real.exp (-nu * (t : ℝ)) +
        17 / (8 * lam) + 2 / nu + 5 / (4 * (rho + 6)) := by
    have hid : rho * q t - Real.exp (-4 * (t : ℝ)) * u 0 =
        (g t - c * v t) + (u t - Real.exp (-4 * (t : ℝ)) * u 0) := by dsimp [g]; ring
    rw [hid]
    calc
      _ ≤ |g t - c * v t| + |u t - Real.exp (-4 * (t : ℝ)) * u 0| := abs_add_le _ _
      _ ≤ |g t| + |c * v t| + |u t - Real.exp (-4 * (t : ℝ)) * u 0| :=
        add_le_add (abs_sub _ _) (le_refl _)
      _ = |g t| + |c| * |v t| + |u t - Real.exp (-4 * (t : ℝ)) * u 0| := by rw [abs_mul]
      _ ≤ (((rho + 17) / 16) * Real.exp (-lam * (t : ℝ)) + 17 / (8 * lam)) +
          4 * ((1 / 4 : ℝ) * Real.exp (-nu * (t : ℝ)) + 1 / (2 * nu)) +
          5 / (4 * (rho + 6)) :=
        add_le_add (add_le_add (hG t)
          (mul_le_mul hc (hV t) (abs_nonneg _) (by norm_num))) (hU t)
      _ = _ := by
        simp only [div_eq_mul_inv, mul_inv_rev]
        ring
  refine ⟨?_, ?_⟩
  · simpa only [h2] using hInt 2 t
  · have hq : q t = ∫ w : E, D (w t) ^ 2 ∂P := by simpa only [h2, q] using hActual t 2
    have hu : u 0 = U (z0 : G → ℝ) := by change m 0 0 = _; rw [hm0]; exact h0 _
    rw [hq, hu] at hFinal
    simpa only [lam, nu, add_comm rho 6] using hFinal

end Rhone.Diffusion
