/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Rhone.Diffusion.TwoLocus.CompleteLinkage
public import Rhone.Diffusion.TwoLocusStationary

/-!
# Expected founder-background leakage under recombination -/

@[expose] public section

namespace Rhone.Diffusion

open MeasureTheory MvPolynomial Filter Topology Set
open scoped NNReal BoundedContinuousFunction

theorem twoLocus_founder_leakage_expectation_le
    {KA KB : ℕ} {sigma rho : ℝ} (hRho : 0 ≤ rho)
    {piA : Fin KA → ℝ} {piB : Fin KB → ℝ}
    {i0 : Fin KA} {j0 : Fin KB}
    {x0 : gameteSimplex KA KB}
    {P : Measure C(ℝ≥0, Fin KA × Fin KB → ℝ)}
    (hP : IsProbabilityMeasure P ∧
      (∀ᵐ w ∂P, w 0 = (x0 : Fin KA × Fin KB → ℝ)) ∧
      (∀ᵐ w ∂P, ∀ t : ℝ≥0, w t ∈ gameteSimplex KA KB) ∧
      (∀ f : MvPolynomial (Fin KA × Fin KB) ℝ,
        ∀ s t : ℝ≥0, s ≤ t →
        ∀ (k : ℕ) (r : Fin k → ℝ≥0), (∀ j, r j ≤ s) →
        ∀ h : (Fin k → Fin KA × Fin KB → ℝ) →ᵇ ℝ,
          (∫ w, (MvPolynomial.eval (w t) f - MvPolynomial.eval (w s) f -
            ∫ u in (s : ℝ)..t, MvPolynomial.eval (w u.toNNReal)
              (twoLocusGenerator 0 0 rho piA piB i0 sigma f)) *
              h (fun j => w (r j)) ∂P) = 0))
    (hFounder : ∀ j : Fin KB, j ≠ j0 →
      (x0 : Fin KA × Fin KB → ℝ) (i0, j) = 0)
    (T : ℝ≥0) :
    (∫ w, (∑ j ∈ Finset.univ.erase j0, w T (i0, j)) ∂P) ≤
      rho * (T : ℝ) * Real.exp (|sigma| * (T : ℝ)) / 4 := by
  classical
  let G := Fin KA × Fin KB
  let E := C(ℝ≥0, G → ℝ)
  let : IsProbabilityMeasure P := hP.1
  let S : Finset (Fin KB) := Finset.univ.erase j0
  let Z : (G → ℝ) → ℝ := fun x => ∑ j ∈ S, x (i0, j)
  let Y : (G → ℝ) → ℝ := fun x => ∑ j, x (i0, j)
  let M : (G → ℝ) → ℝ := fun x => ∑ j ∈ S, ∑ i, x (i, j)
  let b : (G → ℝ) → ℝ := fun x =>
    sigma * Z x * (1 - Y x) + rho * (Y x * M x - Z x)
  have hgeom {x : G → ℝ} (hx : x ∈ gameteSimplex KA KB) :
      0 ≤ Z x ∧ Z x ≤ Y x ∧ 0 ≤ Y x ∧ Y x ≤ 1 ∧
        0 ≤ M x - Z x ∧ M x - Z x ≤ 1 - Y x := by
    have hz : 0 ≤ Z x := Finset.sum_nonneg fun j _ => hx.1 _
    have hzy : Z x ≤ Y x :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset j0 Finset.univ)
        (fun j _ _ => hx.1 _)
    have hy : 0 ≤ Y x := Finset.sum_nonneg fun j _ => hx.1 _
    have hy1 : Y x ≤ 1 := by
      calc
        Y x ≤ ∑ i, ∑ j, x (i, j) :=
          Finset.single_le_sum (fun i _ => Finset.sum_nonneg fun j _ => hx.1 _)
            (Finset.mem_univ i0)
        _ = 1 := by simpa only [Fintype.sum_prod_type] using hx.2
    let v : Fin KA → ℝ := fun i => ∑ j ∈ S, x (i, j)
    have hv (i : Fin KA) : 0 ≤ v i := Finset.sum_nonneg fun j _ => hx.1 _
    have hvr (i : Fin KA) : v i ≤ ∑ j, x (i, j) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset j0 Finset.univ)
        (fun j _ _ => hx.1 _)
    have hms : M x = ∑ i, v i := by dsimp [M, v]; rw [Finset.sum_comm]
    have he := Finset.sum_erase_add Finset.univ v (Finset.mem_univ i0)
    have he' := Finset.sum_erase_add Finset.univ (fun i => ∑ j, x (i, j))
      (Finset.mem_univ i0)
    have htotal : (∑ i, ∑ j, x (i, j)) = 1 := by
      simpa only [Fintype.sum_prod_type] using hx.2
    have hv0 : 0 ≤ ∑ i ∈ Finset.univ.erase i0, v i :=
      Finset.sum_nonneg fun i _ => hv i
    have hv1 : (∑ i ∈ Finset.univ.erase i0, v i) ≤
        ∑ i ∈ Finset.univ.erase i0, ∑ j, x (i, j) :=
      Finset.sum_le_sum fun i _ => hvr i
    change (∑ i ∈ Finset.univ.erase i0, v i) + Z x = ∑ i, v i at he
    change (∑ i ∈ Finset.univ.erase i0, ∑ j, x (i, j)) + Y x = _ at he'
    rw [htotal] at he'
    exact ⟨hz, hzy, hy, hy1, by linarith, by linarith⟩
  have hb {x : G → ℝ} (hx : x ∈ gameteSimplex KA KB) :
      ‖b x‖ ≤ |sigma| * Z x + rho / 4 := by
    obtain ⟨hz, hzy, hy, hy1, hu, hu1⟩ := hgeom hx
    have hr : |Y x * M x - Z x| ≤ 1 / 4 := by
      have h1 := mul_le_mul_of_nonneg_left hu1 hy
      have h2 := mul_le_mul_of_nonneg_left hzy (sub_nonneg.mpr hy1)
      have h3 := mul_nonneg hy hu
      have h4 := mul_nonneg (sub_nonneg.mpr hy1) hz
      rw [abs_le]
      constructor <;> nlinarith [sq_nonneg (Y x - 1 / 2)]
    rw [Real.norm_eq_abs]
    calc
      _ ≤ |sigma * Z x * (1 - Y x)| + |rho * (Y x * M x - Z x)| := abs_add_le _ _
      _ = |sigma| * Z x * (1 - Y x) + rho * |Y x * M x - Z x| := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hz,
          abs_of_nonneg (sub_nonneg.mpr hy1), abs_of_nonneg hRho]
      _ ≤ |sigma| * Z x * 1 + rho * (1 / 4) :=
        add_le_add (mul_le_mul_of_nonneg_left (by linarith)
          (mul_nonneg (abs_nonneg _) hz)) (mul_le_mul_of_nonneg_left hr hRho)
      _ = _ := by ring
  let fZ : MvPolynomial G ℝ := ∑ j ∈ S, X (i0, j)
  have hevalf (x : G → ℝ) : MvPolynomial.eval x fZ = Z x := by simp [fZ, Z]
  have hgen (x : G → ℝ) :
      MvPolynomial.eval x (twoLocusGenerator 0 0 rho piA piB i0 sigma fZ) = b x := by
    have hc (j : Fin KB) :
        MvPolynomial.eval x (twoLocusGenerator 0 0 rho piA piB i0 sigma (X (i0, j))) =
        sigma * x (i0, j) * (1 - Y x) +
          rho * (Y x * (∑ i, x (i, j)) - x (i0, j)) := by
      simp [twoLocusGenerator, neutralGenerator, neutralDrift, selDrift_X,
        margA, margB, Pi.single_apply, apply_ite, Y]
      ring
    have hs : twoLocusGenerator 0 0 rho piA piB i0 sigma fZ =
        ∑ j ∈ S, twoLocusGenerator 0 0 rho piA piB i0 sigma (X (i0, j)) := by
      simp_rw [twoLocusGenerator_eq_simplexDiffusionOp]
      change simplexDiffusionOpLin (twoLocusDrift 0 0 rho piA piB i0 sigma)
        (∑ j ∈ S, X (i0, j)) =
          ∑ j ∈ S, simplexDiffusionOpLin (twoLocusDrift 0 0 rho piA piB i0 sigma)
            (X (i0, j))
      rw [map_sum]
    rw [hs, map_sum]
    simp_rw [hc]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.sum_mul]
    dsimp [b, Z, M]
  let y : ℝ → E → ℝ := fun t w => Z (w t.toNNReal)
  let d : ℝ → E → ℝ := fun t w => b (w t.toNNReal)
  have hyc (t : ℝ) : Continuous (y t) := by
    dsimp only [y, Z]
    fun_prop
  have hytime (w : E) : Continuous (fun t => y t w) := by
    dsimp only [y, Z]
    fun_prop
  have hdc (t : ℝ) : Continuous (d t) := by
    dsimp only [d, b, Z, Y, M]
    fun_prop
  have hdtime (w : E) : Continuous (fun t => d t w) := by
    dsimp only [d, b, Z, Y, M]
    fun_prop
  have hybound (t : ℝ) : ∀ᵐ w ∂P, ‖y t w‖ ≤ 1 := by
    filter_upwards [hP.2.2.1] with w hw
    obtain ⟨hz, hzy, _, hy1, _⟩ := hgeom (hw t.toNNReal)
    rw [Real.norm_eq_abs, abs_of_nonneg hz]
    exact hzy.trans hy1
  have hdbound (t : ℝ) : ∀ᵐ w ∂P, ‖d t w‖ ≤ |sigma| + rho / 4 := by
    filter_upwards [hP.2.2.1] with w hw
    have hh := hb (hw t.toNNReal)
    obtain ⟨hz, hzy, _, hy1, _⟩ := hgeom (hw t.toNNReal)
    have hle := mul_le_mul_of_nonneg_left (hzy.trans hy1) (abs_nonneg sigma)
    change ‖b (w t.toNNReal)‖ ≤ _
    nlinarith
  have hyint (t : ℝ) : Integrable (y t) P :=
    Integrable.of_bound (hyc t).aestronglyMeasurable 1 (hybound t)
  have hdint (t : ℝ) : Integrable (d t) P :=
    Integrable.of_bound (hdc t).aestronglyMeasurable (|sigma| + rho / 4) (hdbound t)
  let m : ℝ → ℝ := fun t => ∫ w, y t w ∂P
  let D : ℝ → ℝ := fun t => ∫ w, d t w ∂P
  have hmc : Continuous m := continuous_of_dominated
    (fun t => (hyc t).aestronglyMeasurable) hybound (integrable_const 1)
    (Eventually.of_forall hytime)
  have hDc : Continuous D := continuous_of_dominated
    (fun t => (hdc t).aestronglyMeasurable) hdbound
    (integrable_const (|sigma| + rho / 4)) (Eventually.of_forall hdtime)
  have hm0 : m 0 = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [hP.2.1] with w hw
    have hz0 : Z (x0 : G → ℝ) = 0 :=
      Finset.sum_eq_zero fun j hj => hFounder j (Finset.mem_erase.mp hj).1
    simpa only [y, Real.toNNReal_zero, hw, Pi.zero_apply] using hz0
  have hmEq (t : ℝ) (ht : 0 ≤ t) : m t = ∫ u in (0 : ℝ)..t, D u := by
    let F : E → ℝ := fun w => ∫ u in (0 : ℝ)..t, d u w
    have hdjoint : Continuous (Function.uncurry d) := by
      dsimp only [Function.uncurry, d, b, Z, Y, M]
      fun_prop
    have hprod : Integrable (Function.uncurry d)
        ((volume.restrict (uIoc (0 : ℝ) t)).prod P) := by
      have : IsFiniteMeasure (volume.restrict (uIoc (0 : ℝ) t)) := by
        rw [uIoc_of_le ht]
        infer_instance
      apply Integrable.of_bound hdjoint.aestronglyMeasurable (|sigma| + rho / 4)
      exact (Measure.ae_prod_iff_ae_ae
        (isClosed_le hdjoint.norm continuous_const).measurableSet).2
        (Eventually.of_forall fun u => hdbound u)
    have hswap : (∫ u in (0 : ℝ)..t, D u) = ∫ w, F w ∂P :=
      intervalIntegral_integral_swap hprod
    have hFint : Integrable F P := by
      dsimp only [F]
      simp_rw [intervalIntegral.integral_of_le ht]
      simpa only [uIoc_of_le ht, Function.uncurry] using hprod.integral_prod_right
    have hmp := hP.2.2.2 fZ 0 t.toNNReal (by positivity) 0
      Fin.elim0 (fun z => z.elim0) (BoundedContinuousFunction.const _ 1)
    simp only [hevalf, hgen, BoundedContinuousFunction.const_apply, mul_one,
      NNReal.coe_zero, Real.coe_toNNReal _ ht] at hmp
    have hmp' : (∫ w, (y t w - y 0 w) - F w ∂P) = 0 := by
      simpa only [y, F, d, Real.toNNReal_zero] using hmp
    have hs1 := integral_sub ((hyint t).sub (hyint 0)) hFint
    have hs2 := integral_sub (hyint t) (hyint 0)
    change (∫ w, y t w - y 0 w - F w ∂P) =
      (∫ w, y t w - y 0 w ∂P) - ∫ w, F w ∂P at hs1
    change (∫ w, y t w - y 0 w ∂P) = m t - m 0 at hs2
    rw [hs1, hs2] at hmp'
    change m t - m 0 - ∫ w, F w ∂P = 0 at hmp'
    rw [hm0, ← hswap] at hmp'
    linarith
  have hderiv (u : ℝ) (hu : 0 ≤ u) : HasDerivWithinAt m (D u) (Ici u) u := by
    have hd := (hDc.integral_hasStrictDerivAt 0 u).hasDerivAt.hasDerivWithinAt
      (s := Ici u)
    exact hd.congr_of_mem (fun z hz => hmEq z (hu.trans hz)) self_mem_Ici
  have hmnon (u : ℝ) : 0 ≤ m u := integral_nonneg_of_ae (by
    filter_upwards [hP.2.2.1] with w hw
    exact (hgeom (hw u.toNNReal)).1)
  have hDle (u : ℝ) : ‖D u‖ ≤ |sigma| * ‖m u‖ + rho / 4 := by
    have hmn : ‖m u‖ = m u := by
      rw [Real.norm_eq_abs, abs_of_nonneg (hmnon u)]
    rw [hmn]
    calc
      ‖D u‖ ≤ ∫ w, ‖d u w‖ ∂P := norm_integral_le_integral_norm _
      _ ≤ ∫ w, (|sigma| * y u w + rho / 4) ∂P := by
        apply integral_mono_ae (hdint u).norm
          (((hyint u).const_mul |sigma|).add (integrable_const (rho / 4)))
        filter_upwards [hP.2.2.1] with w hw
        exact hb (hw u.toNNReal)
      _ = |sigma| * m u + rho / 4 := by
        rw [integral_add ((hyint u).const_mul |sigma|) (integrable_const (rho / 4)),
          integral_const_mul, integral_const]
        simp only [probReal_univ, smul_eq_mul, one_mul, m]
        rfl
  have hG := norm_le_gronwallBound_of_norm_deriv_right_le
    (f := m) (f' := D) (δ := 0) (K := |sigma|) (ε := rho / 4)
    (a := 0) (b := (T : ℝ)) hmc.continuousOn
    (fun u hu => hderiv u hu.1) (by rw [hm0]; simp)
    (fun u _ => hDle u) (T : ℝ) ⟨T.coe_nonneg, le_rfl⟩
  have hGB : gronwallBound 0 |sigma| (rho / 4) (T : ℝ) ≤
      rho * (T : ℝ) * Real.exp (|sigma| * (T : ℝ)) / 4 := by
    by_cases hs : |sigma| = 0
    · rw [hs, gronwallBound_K0]
      simp only [zero_mul, Real.exp_zero, mul_one, zero_add]
      ring_nf
      exact le_rfl
    · have hspos : 0 < |sigma| := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hs)
      have hexp : Real.exp (|sigma| * (T : ℝ)) - 1 ≤
          (|sigma| * (T : ℝ)) * Real.exp (|sigma| * (T : ℝ)) := by
        have hh := mul_le_mul_of_nonneg_right
          (Real.add_one_le_exp (-(|sigma| * (T : ℝ))))
          (Real.exp_pos (|sigma| * (T : ℝ))).le
        have he : Real.exp (-(|sigma| * (T : ℝ))) *
            Real.exp (|sigma| * (T : ℝ)) = 1 := by
          rw [← Real.exp_add]
          simp
        rw [he] at hh
        nlinarith
      rw [gronwallBound_of_K_ne_0 hs]
      simp only [zero_mul, zero_add]
      calc
        _ ≤ (rho / 4 / |sigma|) *
            ((|sigma| * (T : ℝ)) * Real.exp (|sigma| * (T : ℝ))) :=
          mul_le_mul_of_nonneg_left hexp (by positivity)
        _ = _ := by field_simp
  have hmnorm : m (T : ℝ) ≤ ‖m (T : ℝ)‖ := le_abs_self _
  have hG' : ‖m (T : ℝ)‖ ≤ gronwallBound 0 |sigma| (rho / 4) (T : ℝ) := by
    simpa only [sub_zero] using hG
  have hfin := hmnorm.trans (hG'.trans hGB)
  simpa only [m, y, Z, S, Real.toNNReal_coe] using hfin

end Rhone.Diffusion
