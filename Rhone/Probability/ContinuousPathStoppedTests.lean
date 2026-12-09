/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Probability.ContinuousPathMoments
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-! # Extending continuous-path cylinder tests to stopped histories -/

@[expose] public section

namespace Rhone.Probability

open MeasureTheory Set
open scoped NNReal ENNReal BoundedContinuousFunction

theorem integral_mul_path_map_eq_zero_of_cylindrical_moments
    {P : Measure C(ℝ≥0, ℝ)} {D : C(ℝ≥0, ℝ) → ℝ} (hD : Integrable D P) :
    let E := C(ℝ≥0, ℝ)
      ∀ (T : E → E), Measurable T →
      (∀ᵐ w ∂P, ∀ u, T w u ∈ Icc (0 : ℝ) 1) →
      (∀ (I : Finset ℝ≥0) (e : ℝ≥0 → ℕ),
        (∫ w, D w * ∏ u ∈ I, clampUnit (T w u) ^ e u ∂P) = 0) →
      ∀ (g : E → ℝ), Measurable g → ∀ C : ℝ, (∀ w, |g w| ≤ C) →
        (∫ w, D w * g (T w) ∂P) = 0 := by
    let E := C(ℝ≥0, ℝ)
    let fp : E → ℝ := fun w => max (D w) 0
    let fn : E → ℝ := fun w => max (-D w) 0
    have hp : Integrable fp P := hD.pos_part
    have hn : Integrable fn P := hD.neg_part
    have hp0 (w : E) : 0 ≤ fp w := le_max_right _ _
    have hn0 (w : E) : 0 ≤ fn w := le_max_right _ _
    have hsplit (w : E) : fp w - fn w = D w := by
      by_cases h : 0 ≤ D w
      · simp [fp, fn, max_eq_left h, max_eq_right (neg_nonpos.mpr h)]
      · have h' : D w ≤ 0 := (lt_of_not_ge h).le
        simp [fp, fn, max_eq_right h', max_eq_left (neg_nonneg.mpr h')]
    let μp := P.withDensity (fun w => ENNReal.ofReal (fp w))
    let μn := P.withDensity (fun w => ENNReal.ofReal (fn w))
    have : IsFiniteMeasure μp := isFiniteMeasure_withDensity
      ((lintegral_ofReal_ne_top_iff_integrable hp.aestronglyMeasurable
        (ae_of_all _ hp0)).2 hp)
    have : IsFiniteMeasure μn := isFiniteMeasure_withDensity
      ((lintegral_ofReal_ne_top_iff_integrable hn.aestronglyMeasurable
        (ae_of_all _ hn0)).2 hn)
    have hdp (g : E → ℝ) : (∫ w, g w ∂μp) = ∫ w, fp w * g w ∂P := by
      rw [integral_withDensity_eq_integral_toReal_smul₀
        hp.aestronglyMeasurable.aemeasurable.ennreal_ofReal
        (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
      simp only [smul_eq_mul, ENNReal.toReal_ofReal (hp0 _)]
      rfl
    have hdn (g : E → ℝ) : (∫ w, g w ∂μn) = ∫ w, fn w * g w ∂P := by
      rw [integral_withDensity_eq_integral_toReal_smul₀
        hn.aestronglyMeasurable.aemeasurable.ennreal_ofReal
        (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
      simp only [smul_eq_mul, ENNReal.toReal_ofReal (hn0 _)]
      rfl
    let c : ℝ →ᵇ ℝ := (BoundedContinuousFunction.mkOfCompact
      ⟨fun y : Icc (0 : ℝ) 1 => (y : ℝ), continuous_subtype_val⟩).compContinuous
        ⟨Set.projIcc (0 : ℝ) 1 zero_le_one, continuous_projIcc⟩
    have hc (y : ℝ) : c y = Rhone.Probability.clampUnit y := rfl
    have hsupport : MeasurableSet {w : E | ∀ u, w u ∈ Icc (0 : ℝ) 1} := by
      have hclosed : IsClosed (⋂ u : ℝ≥0, {w : E | w u ∈ Icc (0 : ℝ) 1}) :=
        isClosed_iInter fun u => isClosed_Icc.preimage (continuous_eval_const u)
      simpa only [ofPred_forall] using hclosed.measurableSet
    have hweighted (T : E → E) (hT : Measurable T)
        (hTmem : ∀ᵐ w ∂P, ∀ u, T w u ∈ Icc (0 : ℝ) 1)
        (hmom : ∀ (I : Finset ℝ≥0) (e : ℝ≥0 → ℕ),
          (∫ w, D w * ∏ u ∈ I, Rhone.Probability.clampUnit (T w u) ^ e u ∂P) = 0) :
        ∀ (g : E → ℝ), Measurable g → ∀ C : ℝ, (∀ w, |g w| ≤ C) →
          (∫ w, D w * g (T w) ∂P) = 0 := by
      have hpmem : ∀ᵐ w ∂μp.map T, ∀ u, w u ∈ Icc (0 : ℝ) 1 :=
        (ae_map_iff hT.aemeasurable hsupport).2
          ((withDensity_absolutelyContinuous P _).ae_le hTmem)
      have hnmem : ∀ᵐ w ∂μn.map T, ∀ u, w u ∈ Icc (0 : ℝ) 1 :=
        (ae_map_iff hT.aemeasurable hsupport).2
          ((withDensity_absolutelyContinuous P _).ae_le hTmem)
      have heq : μp.map T = μn.map T := by
        apply Rhone.Probability.eq_of_pathMoment_eq hpmem hnmem
        intro I e
        let B : E →ᵇ ℝ := ∏ u ∈ I,
          (c.compContinuous ⟨fun w : E => w u, continuous_eval_const u⟩) ^ e u
        have hB (w : E) : B w = ∏ u ∈ I, Rhone.Probability.clampUnit (w u) ^ e u := by
          simp [B, hc, BoundedContinuousFunction.prod_apply]
        have hBm : Measurable (fun w => B (T w)) := B.continuous.measurable.comp hT
        have hBb : ∀ᵐ w ∂P, ‖B (T w)‖ ≤ ‖B‖ :=
          ae_of_all _ fun w => B.norm_coe_le_norm _
        have hpi := hp.mul_bdd hBm.aestronglyMeasurable hBb
        have hni := hn.mul_bdd hBm.aestronglyMeasurable hBb
        have hzero : (∫ w, D w * B (T w) ∂P) = 0 := by
          simpa only [hB] using hmom I e
        have hdiff : (∫ w, fp w * B (T w) ∂P) - ∫ w, fn w * B (T w) ∂P = 0 := by
          rw [← integral_sub hpi hni]
          calc
            _ = ∫ w, D w * B (T w) ∂P := integral_congr_ae (ae_of_all _ fun w => by
              change fp w * B (T w) - fn w * B (T w) = D w * B (T w)
              rw [← hsplit w]
              ring)
            _ = 0 := hzero
        change (∫ w, (∏ u ∈ I, Rhone.Probability.clampUnit (w u) ^ e u) ∂μp.map T) =
          ∫ w, (∏ u ∈ I, Rhone.Probability.clampUnit (w u) ^ e u) ∂μn.map T
        simp_rw [← hB]
        rw [integral_map hT.aemeasurable B.continuous.aestronglyMeasurable,
          integral_map hT.aemeasurable B.continuous.aestronglyMeasurable, hdp, hdn]
        exact sub_eq_zero.mp hdiff
      intro g hg C hC
      have hgm : Measurable (fun w => g (T w)) := hg.comp hT
      have hgb : ∀ᵐ w ∂P, ‖g (T w)‖ ≤ C := ae_of_all _ fun w => hC _
      have hpi := hp.mul_bdd hgm.aestronglyMeasurable hgb
      have hni := hn.mul_bdd hgm.aestronglyMeasurable hgb
      have hsame : (∫ w, fp w * g (T w) ∂P) = ∫ w, fn w * g (T w) ∂P := by
        rw [← hdp, ← hdn, ← integral_map hT.aemeasurable hg.aestronglyMeasurable,
          ← integral_map hT.aemeasurable hg.aestronglyMeasurable, heq]
      calc
        _ = ∫ w, fp w * g (T w) - fn w * g (T w) ∂P :=
          integral_congr_ae (ae_of_all _ fun w => by rw [← hsplit w]; ring)
        _ = (∫ w, fp w * g (T w) ∂P) - ∫ w, fn w * g (T w) ∂P := integral_sub hpi hni
        _ = 0 := sub_eq_zero.mpr hsame
    exact hweighted

def stopContinuousPath (s : ℝ≥0) (w : C(ℝ≥0, ℝ)) : C(ℝ≥0, ℝ) :=
  ⟨fun u => w (min u s), w.continuous.comp (continuous_id.min continuous_const)⟩

theorem continuous_stopContinuousPath (s : ℝ≥0) :
    Continuous (stopContinuousPath s) :=
  ContinuousMap.continuous_precomp
    ⟨fun u : ℝ≥0 => min u s, continuous_id.min continuous_const⟩

theorem integral_mul_stoppedPath_eq_zero_of_cylinders
    {P : Measure C(ℝ≥0, ℝ)} {D : C(ℝ≥0, ℝ) → ℝ} (hD : Integrable D P)
    (hpath : ∀ᵐ w ∂P, ∀ u, w u ∈ Icc (0 : ℝ) 1) (s : ℝ≥0)
    (hcyl : ∀ (k : ℕ) (r : Fin k → ℝ≥0), (∀ j, r j ≤ s) →
      ∀ h : (Fin k → ℝ) →ᵇ ℝ, (∫ w, D w * h (fun j => w (r j)) ∂P) = 0)
    (g : C(ℝ≥0, ℝ) → ℝ) (hg : Measurable g) (C : ℝ) (hgb : ∀ w, |g w| ≤ C) :
    (∫ w, D w * g (stopContinuousPath s w) ∂P) = 0 := by
  classical
  let c : ℝ →ᵇ ℝ := (BoundedContinuousFunction.mkOfCompact
    ⟨fun y : Icc (0 : ℝ) 1 => (y : ℝ), continuous_subtype_val⟩).compContinuous
      ⟨Set.projIcc (0 : ℝ) 1 zero_le_one, continuous_projIcc⟩
  have hc (y : ℝ) : c y = clampUnit y := rfl
  apply integral_mul_path_map_eq_zero_of_cylindrical_moments hD (stopContinuousPath s)
    (continuous_stopContinuousPath s).measurable
    (hpath.mono fun w hw u => hw (min u s)) ?_ g hg C hgb
  intro I e
  let k := Fintype.card I
  let eqv : Fin k ≃ I := (Fintype.equivFin I).symm
  let r : Fin k → ℝ≥0 := fun j => min (eqv j : ℝ≥0) s
  let H : (Fin k → ℝ) →ᵇ ℝ := ∏ j : Fin k,
    (c.compContinuous ⟨fun z => z j, continuous_apply j⟩) ^ e (eqv j)
  have he (w : C(ℝ≥0, ℝ)) : H (fun j => w (r j)) =
      ∏ u ∈ I, clampUnit (stopContinuousPath s w u) ^ e u := by
    simp only [H, BoundedContinuousFunction.prod_apply, BoundedContinuousFunction.pow_apply,
      BoundedContinuousFunction.compContinuous_apply, ContinuousMap.coe_mk, hc]
    rw [← Finset.prod_coe_sort I]
    exact Fintype.prod_equiv eqv _ _ (fun _ => rfl)
  simpa only [he] using hcyl k r (fun j => min_le_right _ _) H

end Rhone.Probability
