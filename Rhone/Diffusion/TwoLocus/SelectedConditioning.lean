/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Rhone.Diffusion.TwoLocus.MarginalLaw
public import Rhone.Diffusion.WrightFisher.Selection.Conditioning
public import Mathlib.Topology.ContinuousMap.Weierstrass

/-!
# Joint vector-history density under favored-allele fixation -/

@[expose] public section

namespace Rhone.Diffusion

open MeasureTheory Polynomial Filter Topology Set Probability
open scoped NNReal BoundedContinuousFunction

theorem twoLocus_integral_cond_favored_first_one_cylinder
    {KA KB : ℕ} {thetaB rho sigma : ℝ}
    {piA : Fin KA → ℝ} {piB : Fin KB → ℝ}
    (hPiB : ∑ j, piB j = 1) {i0 : Fin KA}
    {x0 : Fin KA × Fin KB → ℝ}
    {P : Measure C(ℝ≥0, Fin KA × Fin KB → ℝ)}
    (hP : IsProbabilityMeasure P ∧
      (∀ᵐ w ∂P, w 0 = x0) ∧
      (∀ᵐ w ∂P, ∀ t : ℝ≥0, w t ∈ gameteSimplex KA KB) ∧
      (∀ f : MvPolynomial (Fin KA × Fin KB) ℝ,
        ∀ s t : ℝ≥0, s ≤ t →
        ∀ (k : ℕ) (r : Fin k → ℝ≥0), (∀ j, r j ≤ s) →
        ∀ h : (Fin k → Fin KA × Fin KB → ℝ) →ᵇ ℝ,
          (∫ w, (MvPolynomial.eval (w t) f - MvPolynomial.eval (w s) f -
            ∫ u in (s : ℝ)..t, MvPolynomial.eval (w u.toNNReal)
              (twoLocusGenerator 0 thetaB rho piA piB i0 sigma f)) *
              h (fun j => w (r j)) ∂P) = 0))
    (hx : 0 < MvPolynomial.eval x0 (margA (KB := KB) i0))
    (t : ℝ≥0) (k : ℕ) (r : Fin k → ℝ≥0)
    (hr : ∀ j, r j ≤ t)
    (h : (Fin k → Fin KA × Fin KB → ℝ) →ᵇ ℝ) :
    (∫ w, h (fun j => w (r j))
      ∂ProbabilityTheory.cond P
        ((twoLocusFavoredHalfPath (KB := KB) i0) ⁻¹' wfFirstOneBeforeZero)) =
      (∫ w, kimuraFixationFn (sigma / 2)
        (MvPolynomial.eval (w t) (margA (KB := KB) i0)) *
        h (fun j => w (r j)) ∂P) /
          kimuraFixationFn (sigma / 2)
            (MvPolynomial.eval x0 (margA (KB := KB) i0)) := by
  classical
  let G := Fin KA × Fin KB
  let E := C(ℝ≥0, G → ℝ)
  let Y : (G → ℝ) → ℝ := fun x => MvPolynomial.eval x (margA (KB := KB) i0)
  have hYc : Continuous Y := MvPolynomial.continuous_eval _
  have hYunit : ∀ z ∈ gameteSimplex KA KB, Y z ∈ Icc (0 : ℝ) 1 := by
    intro z hz
    have he : Y z = ∑ j, z (i0, j) := by simp [Y, margA]
    rw [he]
    refine ⟨Finset.sum_nonneg fun j _ => hz.1 _, ?_⟩
    calc
      ∑ j, z (i0, j) ≤ ∑ i, ∑ j, z (i, j) :=
        Finset.single_le_sum (fun i _ => Finset.sum_nonneg fun j _ => hz.1 _)
          (Finset.mem_univ i0)
      _ = 1 := by simpa only [Fintype.sum_prod_type] using hz.2
  have hmemY : ∀ᵐ w ∂P, ∀ u : ℝ≥0, Y (w u) ∈ Icc (0 : ℝ) 1 :=
    hP.2.2.1.mono fun w hw u => hYunit _ (hw u)
  have := hP.1
  let f := kimuraFixationFn (sigma / 2)
  obtain ⟨hf, m, M, hm, _, hgeometry⟩ := kimuraFixationFn_geometry (sigma / 2)
  have hJoint : ∀ (s t : ℝ≥0), s ≤ t →
      ∀ (k : ℕ) (r : Fin k → ℝ≥0), (∀ j, r j ≤ s) →
      ∀ h : (Fin k → G → ℝ) →ᵇ ℝ,
        (∫ w, (f (Y (w t)) - f (Y (w s))) * h (fun j => w (r j)) ∂P) = 0 := by
    intro s t hst k r hr h
    let b : ℝ → ℝ := fun z => sigma * z * (1 - z)
    let A : (ℝ → ℝ) → ℝ → ℝ := fun g z =>
      z * (1 - z) * deriv (deriv g) z + b z * deriv g z
    let H : E → ℝ := fun w => h (fun j => w (r j))
    let defect (g : ℝ → ℝ) (w : E) :=
      (g (Y (w t)) - g (Y (w s)) - ∫ u in (s : ℝ)..t, A g (Y (w u.toNNReal))) * H w
    have hHc : Continuous H := h.continuous.comp (continuous_pi fun j => continuous_eval_const _)
    have hHb : ∀ w, ‖H w‖ ≤ ‖h‖ := fun w => h.norm_coe_le_norm _
    have hfc : Continuous f := hf.continuous
    have hfd : Differentiable ℝ f := hf.differentiable (by norm_num)
    have hf1 : ContDiff ℝ 1 (deriv f) :=
      (contDiff_succ_iff_deriv (n := 1)).mp (show ContDiff ℝ (1 + 1) f from hf) |>.2.2
    have hf1c : Continuous (deriv f) := hf1.continuous
    have hf1d : Differentiable ℝ (deriv f) := hf1.differentiable (by norm_num)
    have hf2c := continuous_deriv_deriv_of_contDiff_two hf
    have hAc : Continuous (A f) := by
      change Continuous (fun z => z * (1 - z) * deriv (deriv f) z + b z * deriv f z)
      fun_prop
    have hdefI : ∀ g : ℝ → ℝ, Continuous g → Continuous (A g) → Integrable (defect g) P := by
      intro g hgc hAg
      obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hgc.continuousOn
      obtain ⟨D, hD⟩ := isCompact_Icc.exists_bound_of_continuousOn hAg.continuousOn
      have hgi : ∀ v : ℝ≥0, Integrable (fun w : E => g (Y (w v))) P := by
        intro v
        apply Integrable.mono' (integrable_const |B|)
          (hgc.comp (hYc.comp (continuous_eval_const v))).aestronglyMeasurable
        filter_upwards [hmemY] with w hw
        exact (hB (Y (w v)) (hw v)).trans (le_abs_self B)
      have hJc : Continuous (fun w : E => ∫ u in (s : ℝ)..t, A g (Y (w u.toNNReal))) :=
        intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
          (f := fun (w : E) (u : ℝ) => A g (Y (w u.toNNReal)))
          (hAg.comp (hYc.comp (continuous_eval.comp
            (continuous_fst.prodMk (continuous_real_toNNReal.comp continuous_snd))))) _ _
      have hJi : Integrable (fun w : E => ∫ u in (s : ℝ)..t, A g (Y (w u.toNNReal))) P := by
        apply Integrable.mono' (integrable_const (|D| * |(t : ℝ) - s|)) hJc.aestronglyMeasurable
        filter_upwards [hmemY] with w hw
        exact intervalIntegral.norm_integral_le_of_norm_le_const fun u _ =>
          (hD _ (hw _)).trans (le_abs_self D)
      exact ((hgi t).sub (hgi s) |>.sub hJi).mul_bdd hHc.aestronglyMeasurable (ae_of_all _ hHb)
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
      let p : ℝ[X] := C (f 0) + C (deriv f 0) * X +
        ∑ j ∈ Finset.range (q.natDegree + 1),
          C (q.coeff j / (((j : ℝ) + 1) * ((j : ℝ) + 2))) * X ^ (j + 2)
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
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (show ContinuousOn b (Icc (0 : ℝ) 1) by fun_prop)
    let L : ℝ := (2 + |(t : ℝ) - s| * (1 + |B|)) * ‖h‖
    have hL : 0 ≤ L := by dsimp [L]; positivity
    have hmain : ∀ ε : ℝ, 0 < ε → |∫ w, defect f w ∂P| ≤ L * ε := by
      intro ε hε
      obtain ⟨p, hp0, hp1, hp2⟩ := happrox ε hε
      have hpAc : Continuous (A (fun z => p.eval z)) := by
        change Continuous (fun z => z * (1 - z) * deriv (deriv (fun y => p.eval y)) z +
          b z * deriv (fun y => p.eval y) z)
        have he : deriv (fun y => p.eval y) = fun y => p.derivative.eval y :=
          funext fun z => p.deriv
        rw [he]
        simp only [Polynomial.deriv]
        fun_prop
      have hzero : (∫ w, defect (fun z => p.eval z) w ∂P) = 0 := by
        let q := p.eval₂ MvPolynomial.C (margA (KB := KB) i0)
        have heval (z : G → ℝ) : MvPolynomial.eval z q = p.eval (Y z) := by
          simp [q, Y, Polynomial.eval₂_eq_sum, Polynomial.eval_eq_sum, Polynomial.sum]
        have hgen (z : G → ℝ) (hz : z ∈ gameteSimplex KA KB) :
            MvPolynomial.eval z (twoLocusGenerator 0 thetaB rho piA piB i0 sigma q) =
              A (fun y => p.eval y) (Y z) := by
          have he := twoLocusGenerator_favoredMarginal_half 0 thetaB rho piA hPiB
            i0 sigma hz.2 p
          simp only [zero_mul] at he
          have ha : A (fun y => p.eval y) (Y z) =
              2 * wfSelectionMutationGenerator (sigma / 2) 0 0
                (fun y => p.eval y) (Y z) := by
            dsimp [A, b, wfSelectionMutationGenerator, wfGenerator]
            ring
          change MvPolynomial.eval z
            (twoLocusGenerator 0 thetaB rho piA piB i0 sigma q) / 2 =
              wfSelectionMutationGenerator (sigma / 2) 0 0 (fun y => p.eval y) (Y z) at he
          linarith only [he, ha]
        have hmp := hP.2.2.2 q s t hst k r hr h
        calc
          _ = ∫ w, (MvPolynomial.eval (w t) q - MvPolynomial.eval (w s) q -
              ∫ u in (s : ℝ)..t, MvPolynomial.eval (w u.toNNReal)
                (twoLocusGenerator 0 thetaB rho piA piB i0 sigma q)) *
                h (fun j => w (r j)) ∂P := by
            apply integral_congr_ae
            filter_upwards [hP.2.2.1] with w hw
            have hi : (∫ u in (s : ℝ)..t, MvPolynomial.eval (w u.toNNReal)
                (twoLocusGenerator 0 thetaB rho piA piB i0 sigma q)) =
                  ∫ u in (s : ℝ)..t, A (fun z => p.eval z) (Y (w u.toNNReal)) := by
              apply intervalIntegral.integral_congr
              intro u _
              exact hgen _ (hw _)
            simp only [heval, hi, defect, H]
          _ = 0 := hmp
      have hAerr : ∀ z ∈ Icc (0 : ℝ) 1,
          |A (fun z => p.eval z) z - A f z| ≤ (1 + |B|) * ε := by
        intro z hz
        have he : deriv (fun y => p.eval y) = fun y => p.derivative.eval y :=
          funext fun z => p.deriv
        have hzprod : 0 ≤ z * (1 - z) := mul_nonneg hz.1 (sub_nonneg.mpr hz.2)
        have hzprod1 : z * (1 - z) ≤ 1 := by nlinarith [sq_nonneg z]
        have hb := (hB z hz).trans (le_abs_self B)
        change |z * (1 - z) * deriv (deriv (fun y => p.eval y)) z +
          b z * deriv (fun y => p.eval y) z -
          (z * (1 - z) * deriv (deriv f) z + b z * deriv f z)| ≤ _
        rw [he]
        simp only [Polynomial.deriv]
        have hi : z * (1 - z) * p.derivative.derivative.eval z + b z * p.derivative.eval z -
            (z * (1 - z) * deriv (deriv f) z + b z * deriv f z) =
            z * (1 - z) * (p.derivative.derivative.eval z - deriv (deriv f) z) +
            b z * (p.derivative.eval z - deriv f z) := by ring
        rw [hi]
        calc
          _ ≤ |z * (1 - z) * (p.derivative.derivative.eval z - deriv (deriv f) z)| +
              |b z * (p.derivative.eval z - deriv f z)| := abs_add_le _ _
          _ ≤ ε + |B| * ε := by
            rw [abs_mul, abs_of_nonneg hzprod, abs_mul]
            exact add_le_add ((mul_le_mul_of_nonneg_left (hp2 z hz) (by positivity)).trans
              (mul_le_of_le_one_left hε.le hzprod1))
              (mul_le_mul hb (hp1 z hz) (abs_nonneg _) (abs_nonneg _))
          _ = (1 + |B|) * ε := by ring
      have hbound : ∀ᵐ w ∂P, ‖defect (fun z => p.eval z) w - defect f w‖ ≤ L * ε := by
        filter_upwards [hmemY] with w hw
        have hj : |(∫ u in (s : ℝ)..t, A (fun z => p.eval z) (Y (w u.toNNReal))) -
            ∫ u in (s : ℝ)..t, A f (Y (w u.toNNReal))| ≤ (1 + |B|) * ε * |(t : ℝ) - s| := by
          rw [← intervalIntegral.integral_sub
            (f := fun u : ℝ => A (fun z => p.eval z) (Y (w u.toNNReal)))
            (g := fun u : ℝ => A f (Y (w u.toNNReal)))
            ((hpAc.comp
              (hYc.comp (w.continuous.comp continuous_real_toNNReal))).intervalIntegrable _ _)
            ((hAc.comp
              (hYc.comp (w.continuous.comp continuous_real_toNNReal))).intervalIntegrable _ _)]
          simpa only [Real.norm_eq_abs] using
            (intervalIntegral.norm_integral_le_of_norm_le_const
              (f := fun u : ℝ => A (fun z => p.eval z) (Y (w u.toNNReal)) - A f (Y (w u.toNNReal)))
              (a := (s : ℝ)) (b := (t : ℝ)) (C := (1 + |B|) * ε)
              (fun u _ => hAerr (Y (w u.toNNReal)) (hw u.toNNReal)))
        have he : defect (fun z => p.eval z) w - defect f w =
            ((p.eval (Y (w t)) - f (Y (w t))) - (p.eval (Y (w s)) - f (Y (w s))) -
              ((∫ u in (s : ℝ)..t, A (fun z => p.eval z) (Y (w u.toNNReal))) -
                ∫ u in (s : ℝ)..t, A f (Y (w u.toNNReal)))) * H w := by dsimp [defect]; ring
        rw [he, norm_mul, Real.norm_eq_abs]
        have hd := (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans
          (add_le_add (hp0 _ (hw t)) (hp0 _ (hw s)))) hj)
        calc
          _ ≤ (ε + ε + ((1 + |B|) * ε * |(t : ℝ) - s|)) * ‖h‖ :=
            mul_le_mul hd (hHb w) (norm_nonneg _) (by positivity)
          _ = L * ε := by dsimp [L]; ring
      have hh := norm_integral_le_of_norm_le_const hbound
      rw [integral_sub (hdefI _ p.continuous hpAc) (hdefI f hfc hAc), hzero, zero_sub,
        norm_neg, probReal_univ, mul_one] at hh
      exact hh
    have hAf : ∀ z, A f z = 0 := by
      intro z
      have hz := wfGeneratorSel_kimuraFixationFn (sigma / 2) z
      dsimp [wfGeneratorSel, wfGenerator] at hz
      dsimp [A, b, f]
      linear_combination 2 * hz
    have heq : (∫ w, defect f w ∂P) =
        ∫ w, (f (Y (w t)) - f (Y (w s))) * h (fun j => w (r j)) ∂P := by
      simp only [defect, H, hAf, intervalIntegral.integral_zero, sub_zero]
    rw [← heq]
    apply abs_eq_zero.mp
    apply le_antisymm _ (abs_nonneg _)
    by_contra hn
    have hp : 0 < |∫ w, defect f w ∂P| := lt_of_not_ge hn
    have he := hmain (|∫ w, defect f w ∂P| / (L + 1)) (div_pos hp (by positivity))
    have hlt : L * (|∫ w, defect f w ∂P| / (L + 1)) < |∫ w, defect f w ∂P| := by
      have heq := div_mul_cancel₀ (|∫ w, defect f w ∂P|) (by positivity : L + 1 ≠ 0)
      nlinarith
    exact (not_lt_of_ge he) hlt
  let V : E → C(ℝ≥0, ℝ) := twoLocusFavoredHalfPath i0
  have hVc : Continuous V :=
    (ContinuousMap.continuous_postcomp ⟨Y, hYc⟩).comp
      (ContinuousMap.continuous_precomp ⟨fun u : ℝ≥0 => (1 / 2 : ℝ≥0) * u,
        continuous_const.mul continuous_id⟩)
  have hVraw (w : E) (u : ℝ≥0) : V w (2 * u) = Y (w u) := by
    change Y (w ((1 / 2 : ℝ≥0) * (2 * u))) = Y (w u)
    have he : (1 / 2 : ℝ≥0) * (2 * u) = u := by ring
    rw [he]
  have hscalar : IsWrightFisherSelectionMutationDiffusionLaw (sigma / 2) 0 0
      (Y x0) (P.map V) := by
    simpa only [zero_mul, twoLocusFavoredHalfLaw] using
      (twoLocus_favoredMarginal_half (thetaA := 0) hPiB hP)
  let F : Set E := V ⁻¹' wfFirstOneBeforeZero
  have hF : MeasurableSet F := measurableSet_wfFirstOneBeforeZero.preimage hVc.measurable
  have hmass : P F = ENNReal.ofReal (f (Y x0)) := by
    have he := hscalar.first_one_before_zero_probability
    change (P.map V) wfFirstOneBeforeZero = ENNReal.ofReal (f (Y x0)) at he
    rw [Measure.map_apply hVc.measurable measurableSet_wfFirstOneBeforeZero] at he
    exact he
  have hxscale : 0 < f (Y x0) :=
    (mul_pos hm hx).trans_le (hgeometry (Y x0) hscalar.start_mem).2.2.1
  have hmasspos : P F ≠ 0 := by
    rw [hmass]
    exact (ENNReal.ofReal_pos.mpr hxscale).ne'
  have : IsProbabilityMeasure (ProbabilityTheory.cond P F) :=
    ProbabilityTheory.cond_isProbabilityMeasure hmasspos
  have hrange : ∀ z ∈ Icc (0 : ℝ) 1, f z ∈ Icc (0 : ℝ) 1 := by
    intro z hz
    rcases hgeometry z hz with ⟨_, _, hlo, _, hclo, _⟩
    have hp := mul_nonneg hm.le (sub_nonneg.mpr hz.2)
    exact ⟨(mul_nonneg hm.le hz.1).trans hlo, by linarith only [hp, hclo]⟩
  let H : E → ℝ := fun w => h (fun j => w (r j))
  let S : ℝ → ℝ := fun z => f (clampUnit z)
  have hSc : Continuous S := hf.continuous.comp continuous_clampUnit
  have hSb : ∀ z, ‖S z‖ ≤ 1 := by
    intro z
    have hz := hrange _ (clampUnit_mem z)
    rw [Real.norm_eq_abs, abs_of_nonneg hz.1]
    exact hz.2
  have hHc : Continuous H :=
    h.continuous.comp (continuous_pi fun j => continuous_eval_const (r j))
  have hHb : ∀ w, ‖H w‖ ≤ ‖h‖ := fun w => h.norm_coe_le_norm _
  have hbound : ∀ u : ℝ≥0, ∀ w : E, ‖S (Y (w u)) * H w‖ ≤ ‖h‖ := by
    intro u w
    calc
      _ ≤ ‖S (Y (w u))‖ * ‖H w‖ := norm_mul_le _ _
      _ ≤ 1 * ‖h‖ := mul_le_mul (hSb _) (hHb _) (norm_nonneg _) zero_le_one
      _ = _ := one_mul _
  have hweighted : ∀ u : ℝ≥0, Integrable (fun w : E => S (Y (w u)) * H w) P :=
    fun u => (integrable_const ‖h‖).mono'
      ((hSc.comp (hYc.comp (continuous_eval_const u))).mul hHc).aestronglyMeasurable
      (Eventually.of_forall (hbound u))
  have hraw : ∀ u : ℝ≥0, Integrable (fun w : E => f (Y (w u)) * H w) P := by
    intro u
    apply (hweighted u).congr
    filter_upwards [hmemY] with w hw
    simp only [S, clampUnit_of_mem (hw u)]
  have hmean : ∀ u : ℝ≥0, t ≤ u →
      (∫ w, S (Y (w u)) * H w ∂P) = ∫ w, f (Y (w t)) * H w ∂P := by
    intro u hu
    have he := hJoint t u hu k r hr h
    change (∫ w, (f (Y (w u)) - f (Y (w t))) * H w ∂P) = 0 at he
    simp_rw [sub_mul] at he
    rw [integral_sub (hraw u) (hraw t)] at he
    calc
      _ = ∫ w, f (Y (w u)) * H w ∂P := by
        apply integral_congr_ae
        filter_upwards [hmemY] with w hw
        simp only [S, clampUnit_of_mem (hw u)]
      _ = _ := sub_eq_zero.mp he
  let U : ℕ → ℝ≥0 := fun n => t + (n : ℝ≥0)
  have hfuture : ∀ n, t ≤ U n := fun n => le_add_of_nonneg_right (by positivity)
  have hscalarAE := ae_of_ae_map hVc.measurable.aemeasurable
    (hscalar.boundary_absorbing_ae.and hscalar.boundary_hit_ae)
  have hlimit : ∀ᵐ w ∂P, Tendsto (fun n => S (Y (w (U n)))) atTop
      (𝓝 (F.indicator (fun _ => (1 : ℝ)) w)) := by
    filter_upwards [hscalarAE] with w hw
    obtain ⟨ha, hh⟩ := hw
    have hlate (s : ℝ≥0) (z : ℝ) (hz : ∀ v : ℝ≥0, s ≤ v → V w v = z) :
        ∀ᶠ n in atTop, Y (w (U n)) = z := by
      obtain ⟨n, hn⟩ := exists_nat_ge s
      filter_upwards [eventually_ge_atTop n] with j hj
      rw [← hVraw]
      apply hz
      have hnj : (n : ℝ≥0) ≤ (j : ℝ≥0) := by exact_mod_cast hj
      have hjU : (j : ℝ≥0) ≤ 2 * U j := by dsimp [U]; nlinarith [t.2]
      exact hn.trans (hnj.trans hjU)
    by_cases hwF : w ∈ F
    · have hFmem := hwF
      obtain ⟨s, hs, _⟩ := hFmem
      have he := hlate s 1 (fun u hu => ha.2 s u hu hs)
      apply tendsto_const_nhds.congr'
      filter_upwards [he] with n hn
      simp only [hn, S, f, Set.indicator_of_mem hwF,
        clampUnit_of_mem (show (1 : ℝ) ∈ Icc 0 1 by norm_num), kimuraFixationFn_one]
    · obtain ⟨s, hs | hs⟩ := hh
      · have he := hlate s 0 (fun u hu => ha.1 s u hu hs)
        apply tendsto_const_nhds.congr'
        filter_upwards [he] with n hn
        simp only [hn, S, f, Set.indicator_of_notMem hwF,
          clampUnit_of_mem (show (0 : ℝ) ∈ Icc 0 1 by norm_num), kimuraFixationFn_zero]
      · exact (hwF ⟨s, hs, fun u hu hz => by
          have he := ha.1 u s hu hz
          rw [hs] at he
          exact one_ne_zero he⟩).elim
  have hterminal := tendsto_integral_of_dominated_convergence (fun _ => ‖h‖)
    (fun n => (hweighted (U n)).aestronglyMeasurable) (integrable_const ‖h‖)
    (fun n => Eventually.of_forall (hbound (U n)))
    (hlimit.mono fun w hw => hw.mul_const (H w))
  have hpreserved : Tendsto (fun n => ∫ w, S (Y (w (U n))) * H w ∂P) atTop
      (𝓝 (∫ w, f (Y (w t)) * H w ∂P)) := by
    have he : ∀ n, (∫ w, S (Y (w (U n))) * H w ∂P) = ∫ w, f (Y (w t)) * H w ∂P :=
      fun n => hmean (U n) (hfuture n)
    simpa only [he] using (tendsto_const_nhds :
      Tendsto (fun _ : ℕ => ∫ w, f (Y (w t)) * H w ∂P) atTop _)
  have hdensity : (∫ w, F.indicator H w ∂P) = ∫ w, f (Y (w t)) * H w ∂P := by
    have he := tendsto_nhds_unique hterminal hpreserved
    calc
      _ = ∫ w, F.indicator (fun _ => (1 : ℝ)) w * H w ∂P := by
        apply integral_congr_ae
        exact Eventually.of_forall fun w => by by_cases hw : w ∈ F <;> simp [hw]
      _ = _ := he
  change (∫ w, H w ∂ProbabilityTheory.cond P F) =
    (∫ w, f (Y (w t)) * H w ∂P) / f (Y x0)
  rw [ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv, hmass,
    ENNReal.toReal_ofReal hxscale.le, smul_eq_mul, ← integral_indicator hF, hdensity]
  exact inv_mul_eq_div _ _

end Rhone.Diffusion
