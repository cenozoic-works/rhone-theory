/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Diffusion.TwoLocus.MarginalGenerator
public import Rhone.Diffusion.ChainPathLimit

/-!
# Favored marginal path law at half speed -/

@[expose] public section

namespace Rhone.Diffusion

open MeasureTheory MvPolynomial Filter Topology Set
open scoped NNReal BoundedContinuousFunction

noncomputable def twoLocusFavoredHalfPath {KA KB : ℕ} (i0 : Fin KA)
    (w : C(ℝ≥0, Fin KA × Fin KB → ℝ)) : C(ℝ≥0, ℝ) :=
  (⟨fun x => MvPolynomial.eval x (margA (KB := KB) i0),
    MvPolynomial.continuous_eval (margA (KB := KB) i0)⟩ :
      C(Fin KA × Fin KB → ℝ, ℝ)).comp
    (w.comp ⟨fun t : ℝ≥0 => (1 / 2 : ℝ≥0) * t,
      continuous_const.mul continuous_id⟩)

noncomputable def twoLocusFavoredHalfLaw {KA KB : ℕ} (i0 : Fin KA)
    (P : Measure C(ℝ≥0, Fin KA × Fin KB → ℝ)) : Measure C(ℝ≥0, ℝ) :=
  P.map (twoLocusFavoredHalfPath i0)

theorem twoLocus_favoredMarginal_half
    {KA KB : ℕ} {thetaA thetaB rho sigma : ℝ}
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
              (twoLocusGenerator thetaA thetaB rho piA piB i0 sigma f)) *
              h (fun j => w (r j)) ∂P) = 0)) :
    IsWrightFisherSelectionMutationDiffusionLaw (sigma / 2)
      (thetaA * piA i0) (thetaA * (1 - piA i0))
      (MvPolynomial.eval x0 (margA (KB := KB) i0))
      (twoLocusFavoredHalfLaw i0 P) := by
  classical
  let G := Fin KA × Fin KB
  let a : ℝ≥0 := 1 / 2
  let Y : (G → ℝ) → ℝ := fun x => MvPolynomial.eval x (margA (KB := KB) i0)
  have hY : Continuous Y := MvPolynomial.continuous_eval _
  have hc : Continuous (twoLocusFavoredHalfPath (KB := KB) i0) :=
    (ContinuousMap.continuous_postcomp ⟨Y, hY⟩).comp
      (ContinuousMap.continuous_precomp ⟨fun t : ℝ≥0 => a * t,
        continuous_const.mul continuous_id⟩)
  have hYmem {x : G → ℝ} (hx : x ∈ gameteSimplex KA KB) : Y x ∈ Icc (0 : ℝ) 1 := by
    have hy : Y x = ∑ j, x (i0, j) := by simp [Y, margA]
    rw [hy]
    refine ⟨Finset.sum_nonneg fun j _ => hx.1 _, ?_⟩
    calc
      ∑ j, x (i0, j) ≤ ∑ i, ∑ j, x (i, j) :=
        Finset.single_le_sum (fun i _ => Finset.sum_nonneg fun j _ => hx.1 _) (Finset.mem_univ i0)
      _ = 1 := by simpa only [Fintype.sum_prod_type] using hx.2
  let : IsProbabilityMeasure P := hP.1
  have hstart : ∀ᵐ v ∂twoLocusFavoredHalfLaw i0 P, v 0 = Y x0 := by
    apply (ae_map_iff hc.measurable.aemeasurable
      (isClosed_eq (continuous_eval_const 0) continuous_const).measurableSet).2
    filter_upwards [hP.2.1] with w hw
    change Y (w (a * 0)) = Y x0
    simp only [mul_zero, hw]
  have hmem : ∀ᵐ v ∂twoLocusFavoredHalfLaw i0 P, ∀ t, v t ∈ Icc (0 : ℝ) 1 := by
    have hmset : MeasurableSet {v : C(ℝ≥0, ℝ) | ∀ t, v t ∈ Icc (0 : ℝ) 1} := by
      have he : {v : C(ℝ≥0, ℝ) | ∀ t, v t ∈ Icc (0 : ℝ) 1} =
          ⋂ t : ℝ≥0, (fun v : C(ℝ≥0, ℝ) => v t) ⁻¹' Icc (0 : ℝ) 1 := by
        ext v
        simp only [mem_iInter, mem_preimage, mem_ofPred_eq]
      rw [he]
      exact (isClosed_iInter fun t : ℝ≥0 =>
        (isClosed_Icc : IsClosed (Icc (0 : ℝ) 1)).preimage
          (continuous_eval_const t)).measurableSet
    apply (ae_map_iff hc.measurable.aemeasurable hmset).2
    filter_upwards [hP.2.2.1] with w hw
    exact fun t => hYmem (hw (a * t))
  refine {
    isProbabilityMeasure := (Measure.isProbabilityMeasure_map_iff
      hc.measurable.aemeasurable).mpr inferInstance
    start := hstart
    mem := hmem
    martingale := ?_ }
  rintro f ⟨p, rfl⟩ s t hst k r hr h
  let q := p.eval₂ MvPolynomial.C (margA (KB := KB) i0)
  let A : ℝ → ℝ := wfSelectionMutationGenerator (sigma / 2)
    (thetaA * piA i0) (thetaA * (1 - piA i0)) (fun z => p.eval z)
  have hA : Continuous A := by
    change Continuous (fun z => wfSelectionMutationGenerator (sigma / 2)
      (thetaA * piA i0) (thetaA * (1 - piA i0)) (fun z => p.eval z) z)
    simp only [wfSelectionMutationGenerator, wfGenerator_eval, Polynomial.deriv]
    fun_prop
  let c : C((Fin k → G → ℝ), (Fin k → ℝ)) :=
    ⟨fun v j => Y (v j), continuous_pi fun j => hY.comp (continuous_apply j)⟩
  have hm := hP.2.2.2 q (a * s) (a * t) (mul_le_mul_of_nonneg_left hst (by positivity))
    k (fun j => a * r j) (fun j => mul_le_mul_of_nonneg_left (hr j) (by positivity))
    (h.compContinuous c)
  have hp (x : G → ℝ) : MvPolynomial.eval x q = p.eval (Y x) := by
    simp [q, Y, Polynomial.eval₂_eq_sum, Polynomial.eval_eq_sum, Polynomial.sum]
  have hi (w : C(ℝ≥0, G → ℝ)) (hw : ∀ t, w t ∈ gameteSimplex KA KB) :
      (∫ u in (s : ℝ)..t, A (Y (w (a * u.toNNReal)))) =
      ∫ u in ((a * s : ℝ≥0) : ℝ)..((a * t : ℝ≥0) : ℝ),
        MvPolynomial.eval (w u.toNNReal)
          (twoLocusGenerator thetaA thetaB rho piA piB i0 sigma q) := by
    let g : ℝ → ℝ := fun u => MvPolynomial.eval (w u.toNNReal)
      (twoLocusGenerator thetaA thetaB rho piA piB i0 sigma q)
    have he (u : ℝ) : A (Y (w (a * u.toNNReal))) = g ((1 / 2 : ℝ) * u) / 2 := by
      have hg := twoLocusGenerator_favoredMarginal_half thetaA thetaB rho piA hPiB
        i0 sigma (hw (a * u.toNNReal)).2 p
      have hn : ((1 / 2 : ℝ) * u).toNNReal = a * u.toNNReal := by
        rw [Real.toNNReal_mul (by norm_num)]
        congr 1
        norm_num [a, Real.toNNReal_div]
      simpa only [g, hn, Y, A, q] using hg.symm
    simp_rw [he]
    rw [intervalIntegral.integral_div, intervalIntegral.integral_comp_mul_left g (by norm_num)]
    norm_num [a, smul_eq_mul]
    congr 1
  let D : C(ℝ≥0, ℝ) → ℝ := fun v =>
    (p.eval (v t) - p.eval (v s) - ∫ u in (s : ℝ)..t, A (v u.toNNReal)) *
      h (fun j => v (r j))
  have hDc : Continuous D := by
    have hj : Continuous fun z : C(ℝ≥0, ℝ) × ℝ => A (z.1 z.2.toNNReal) :=
      hA.comp (continuous_eval.comp
        (continuous_fst.prodMk (continuous_real_toNNReal.comp continuous_snd)))
    exact (((p.continuous.comp (continuous_eval_const t)).sub
      (p.continuous.comp (continuous_eval_const s))).sub
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hj _ _)).mul
      (h.continuous.comp (continuous_pi fun j => continuous_eval_const (r j)))
  change (∫ v, D v ∂P.map (twoLocusFavoredHalfPath i0)) = 0
  rw [integral_map hc.measurable.aemeasurable hDc.aestronglyMeasurable]
  calc
    (∫ w, D (twoLocusFavoredHalfPath i0 w) ∂P) =
        ∫ w, (MvPolynomial.eval (w (a * t)) q - MvPolynomial.eval (w (a * s)) q -
          ∫ u in ((a * s : ℝ≥0) : ℝ)..((a * t : ℝ≥0) : ℝ),
            MvPolynomial.eval (w u.toNNReal)
              (twoLocusGenerator thetaA thetaB rho piA piB i0 sigma q)) *
          (h.compContinuous c) (fun j => w (a * r j)) ∂P := by
      apply integral_congr_ae
      filter_upwards [hP.2.2.1] with w hw
      change (p.eval (Y (w (a * t))) - p.eval (Y (w (a * s))) -
        ∫ u in (s : ℝ)..t, A (Y (w (a * u.toNNReal)))) *
        h (fun j => Y (w (a * r j))) = _
      rw [hi w hw]
      simp only [hp, BoundedContinuousFunction.compContinuous_apply, c, ContinuousMap.coe_mk]
  _ = 0 := hm

end Rhone.Diffusion
