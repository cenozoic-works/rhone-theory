/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Diffusion.TwoLocus.HillRobertsonBoundaryHit
public import Rhone.Diffusion.WrightFisher.BoundaryAbsorption
public import Rhone.Diffusion.WrightFisher.Selection.FixationProbability

/-! # Fixation probability of the equal-effect Hill–Robertson diffusion

Source: durrett2008, §8.3, Theorems 8.14–8.15, pp. 334–336. -/

@[expose] public section

namespace Rhone.Diffusion

open MeasureTheory Filter Topology Set
open scoped NNReal BoundedContinuousFunction

/-- Source: durrett2008, §8.3, Theorem 8.14. -/
theorem IsHillRobertsonDiffusionLaw.boundary_absorbing_ae
    {σ p q : ℝ} {P : Measure C(ℝ≥0, ℝ × ℝ)} (hP : IsHillRobertsonDiffusionLaw σ p q P) :
    ∀ᵐ w ∂P, ∀ s t, s ≤ t → ((w s).1 = 0 ∨ (w s).1 = 1) → (w t).1 = (w s).1 := by
  let _ := hP.isProbabilityMeasure
  obtain ⟨f, hf, hf0, hfpos, hgen⟩ := exists_hillRobertsonFixation_contDiff_harmonic σ
  have hshape (x y : ℝ) (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) :
      f x y ∈ Icc 0 1 ∧ (f x y = 0 ↔ x = 0) ∧ (f x y = 1 ↔ x = 1) := by
    by_cases hy0 : y = 0
    · have hx0 : x = 0 := le_antisymm (hy0 ▸ hxy) hx
      rw [hx0, hy0, hf0 0 0 rfl rfl]
      simp [hillRobertsonFixation]
    have hy' : 0 < y := lt_of_le_of_ne (hx.trans hxy) (Ne.symm hy0)
    obtain ⟨_, m, _, hm, _, hgeo⟩ := kimuraFixationFn_geometry σ
    obtain ⟨_, _, hl, _, hcl, _⟩ := hgeo y ⟨hy'.le, hy⟩
    have hφ0 := (mul_pos hm hy').trans_le hl
    have hφ1 := sub_nonneg.mp ((mul_nonneg hm.le (sub_nonneg.mpr hy)).trans hcl)
    have hr := div_nonneg hx hy'.le
    have hr1 := (div_le_one hy').2 hxy
    rw [hfpos x y hy0, hillRobertsonFixation, ite_eq_right hy0]
    have hprod : x / y * kimuraFixationFn σ y ≤ 1 := by
      calc
        _ ≤ 1 * kimuraFixationFn σ y := mul_le_mul_of_nonneg_right hr1 hφ0.le
        _ ≤ 1 := by simpa only [one_mul] using hφ1
    refine ⟨⟨mul_nonneg hr hφ0.le, hprod⟩, ?_, ?_⟩
    · simp [mul_eq_zero, hφ0.ne', hy0]
    · constructor
      · intro he
        have hy1 : y = 1 := by
          by_contra hy1
          have hφ : kimuraFixationFn σ y < 1 := sub_pos.mp
            ((mul_pos hm (sub_pos.mpr (lt_of_le_of_ne hy hy1))).trans_le hcl)
          have hlt := (mul_le_mul_of_nonneg_right hr1 hφ0.le).trans_lt (by simpa using hφ)
          linarith
        rw [hy1, div_one, kimuraFixationFn_one, mul_one] at he
        exact he
      · intro hx1
        have hy1 : y = 1 := le_antisymm hy (hx1 ▸ hxy)
        simp [hx1, hy1, kimuraFixationFn_one]
  let E := C(ℝ≥0, ℝ × ℝ)
  let fC : C(ℝ × ℝ, ℝ) := ⟨fun z => f z.1 z.2, hf.continuous⟩
  let F : E → C(ℝ≥0, ℝ) := fun w => fC.comp w
  let Q := P.map F
  have hFc : Continuous F := fC.continuous_postcomp
  have : IsProbabilityMeasure Q := by dsimp [Q]; infer_instance
  have hQmem : ∀ᵐ v ∂Q, ∀ t, v t ∈ Icc (0 : ℝ) 1 := by
    have hs : MeasurableSet {v : C(ℝ≥0, ℝ) | ∀ t, v t ∈ Icc (0 : ℝ) 1} := by
      simp only [ofPred_forall]
      exact (isClosed_iInter fun t => isClosed_Icc.preimage (continuous_eval_const t)).measurableSet
    apply (ae_map_iff hFc.measurable.aemeasurable hs).2
    filter_upwards [hP.mem] with w hw
    intro t
    exact (hshape _ _ (hw t).1 (hw t).2.1 (hw t).2.2).1
  have hmart : ∀ s t : ℝ≥0, s ≤ t → ∀ (k : ℕ) (r : Fin k → ℝ≥0), (∀ j, r j ≤ s) →
      ∀ h : (Fin k → ℝ) →ᵇ ℝ, (∫ v, (v t - v s) * h (fun j => v (r j)) ∂Q) = 0 := by
    intro s t hst k r hr h
    let R : C((Fin k → ℝ × ℝ), (Fin k → ℝ)) :=
      ⟨fun z j => fC (z j), continuous_pi fun j => fC.continuous.comp (continuous_apply j)⟩
    have hc : Continuous (fun v : C(ℝ≥0, ℝ) => (v t - v s) * h (fun j => v (r j))) :=
      ((continuous_eval_const t).sub (continuous_eval_const s)).mul
        (h.continuous.comp (continuous_pi fun j => continuous_eval_const (r j)))
    rw [show Q = P.map F from rfl, integral_map hFc.measurable.aemeasurable hc.aestronglyMeasurable]
    calc
      _ = ∫ w, (f (w t).1 (w t).2 - f (w s).1 (w s).2 -
          ∫ u in (s : ℝ)..(t : ℝ), hillRobertsonGenerator σ f (w u.toNNReal).1 (w u.toNNReal).2) *
          h.compContinuous R (fun j => w (r j)) ∂P := by
        apply integral_congr_ae
        filter_upwards [hP.mem] with w hw
        simp only [fun u : ℝ => hgen _ _ (hw u.toNNReal).1 (hw u.toNNReal).2.1 (hw u.toNNReal).2.2,
          intervalIntegral.integral_zero, sub_zero, F, fC, R, ContinuousMap.comp_apply,
          ContinuousMap.coe_mk, BoundedContinuousFunction.compContinuous_apply]
      _ = 0 := hP.martingale f hf s t hst k r hr (h.compContinuous R)
  have hboundary := ae_of_ae_map hFc.measurable.aemeasurable
    (boundary_absorbing_ae_of_coordinate_martingale hQmem hmart)
  filter_upwards [hboundary, hP.mem] with w hb hw
  intro s t hst hs
  have hspecS := hshape _ _ (hw s).1 (hw s).2.1 (hw s).2.2
  have hspecT := hshape _ _ (hw t).1 (hw t).2.1 (hw t).2.2
  rcases hs with h0 | h1
  · rw [h0]
    exact hspecT.2.1.mp (hb.1 s t hst (hspecS.2.1.mpr h0))
  · rw [h1]
    exact hspecT.2.2.mp (hb.2 s t hst (hspecS.2.2.mpr h1))

/-- Source: durrett2008, §8.3, Theorems 8.14–8.15. -/
theorem IsHillRobertsonDiffusionLaw.first_one_before_zero_probability
    {σ p q : ℝ} (hσ : 0 ≤ σ) {P : Measure C(ℝ≥0, ℝ × ℝ)}
    (hP : IsHillRobertsonDiffusionLaw σ p q P) :
    P {w | ∃ t : ℝ≥0, (w t).1 = 1 ∧ ∀ s : ℝ≥0, s ≤ t → (w s).1 ≠ 0} =
      ENNReal.ofReal (hillRobertsonFixation σ p q) := by
  let _ := hP.isProbabilityMeasure
  exact hillRobertson_first_hit_probability_of_boundary_absorption hP.start hP.mem hP.dynkin
    (hP.boundary_hit_ae hσ) hP.boundary_absorbing_ae

/-- Source: durrett2008, §8.3, Theorem 8.15 and p. 337. -/
theorem IsHillRobertsonDiffusionLaw.first_one_before_zero_le_isolated
    {σ p q : ℝ} (hσ : 0 < σ) {P : Measure C(ℝ≥0, ℝ × ℝ)} {Q : Measure C(ℝ≥0, ℝ)}
    (hP : IsHillRobertsonDiffusionLaw σ p q P)
    (hQ : IsWrightFisherSelectionMutationDiffusionLaw σ 0 0 p Q) :
    P {w | ∃ t : ℝ≥0, (w t).1 = 1 ∧ ∀ s : ℝ≥0, s ≤ t → (w s).1 ≠ 0} ≤
      Q {w | ∃ t : ℝ≥0, w t = 1 ∧ ∀ s : ℝ≥0, s ≤ t → w s ≠ 0} := by
  let _ := hP.isProbabilityMeasure
  obtain ⟨w, hw⟩ := (hP.start.and hP.mem).exists
  obtain ⟨hp, hpq, _⟩ := hw.2 0
  rw [hw.1] at hp hpq
  rw [hP.first_one_before_zero_probability hσ.le, hQ.first_one_before_zero_probability]
  exact ENNReal.ofReal_le_ofReal (hillRobertsonFixation_le_isolated hσ hp hpq)

/-- Source: durrett2008, §8.3, Theorem 8.15 and p. 337. -/
theorem IsHillRobertsonDiffusionLaw.first_one_before_zero_lt_isolated
    {σ p q : ℝ} (hσ : 0 < σ) (hp : 0 < p) (hpq : p < q)
    {P : Measure C(ℝ≥0, ℝ × ℝ)} {Q : Measure C(ℝ≥0, ℝ)}
    (hP : IsHillRobertsonDiffusionLaw σ p q P)
    (hQ : IsWrightFisherSelectionMutationDiffusionLaw σ 0 0 p Q) :
    P {w | ∃ t : ℝ≥0, (w t).1 = 1 ∧ ∀ s : ℝ≥0, s ≤ t → (w s).1 ≠ 0} <
      Q {w | ∃ t : ℝ≥0, w t = 1 ∧ ∀ s : ℝ≥0, s ≤ t → w s ≠ 0} := by
  obtain ⟨_, m, _, hm, _, hgeom⟩ := kimuraFixationFn_geometry σ
  have hpos : 0 < kimuraFixationFn σ p := (mul_pos hm hp).trans_le (hgeom p hQ.start_mem).2.2.1
  rw [hP.first_one_before_zero_probability hσ.le, hQ.first_one_before_zero_probability]
  exact (ENNReal.ofReal_lt_ofReal_iff hpos).2 (hillRobertsonFixation_lt_isolated hσ hp hpq)

end Rhone.Diffusion
