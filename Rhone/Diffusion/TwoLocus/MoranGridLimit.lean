/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Diffusion.TwoLocus.PathLawKernel

/-! # Fixed-time grid rows for the two-locus Moran approximation -/

@[expose] public section

namespace Rhone.Diffusion

open MeasureTheory MarkovChain Filter Set Topology
open scoped NNReal ENNReal BoundedContinuousFunction

variable {KA KB : ℕ} {θA θB ρ : ℝ} {πA : Fin KA → ℝ} {πB : Fin KB → ℝ}
variable (hθA : 0 ≤ θA) (hθB : 0 ≤ θB) (hρ : 0 ≤ ρ)
variable (hπA0 : ∀ i, 0 ≤ πA i) (hπB0 : ∀ j, 0 ≤ πB j)
variable (hπA : ∑ i, πA i = 1) (hπB : ∑ j, πB j = 1) (i₀ : Fin KA) (σ : ℝ)

noncomputable def moranGridTransition (t : ℝ≥0) (n : ℕ)
    (v : Fin (n + moranOffset θA θB ρ σ) → Fin KA × Fin KB) :
    ProbabilityMeasure (Fin KA × Fin KB → ℝ) := by
  let P := (moranChain hθA hθB hρ hπA0 hπB0 hπA hπB i₀ σ n).pathLaw v
  let M := n + moranOffset θA θB ρ σ
  let q := ⌈(M : ℝ)^2 * (t : ℝ)⌉₊
  let f (w : ℕ → Fin M → Fin KA × Fin KB) := moranFreq M (w q)
  have hm : Measurable f := (measurable_of_finite (moranFreq M)).comp (measurable_pi_apply q)
  exact ⟨P.map f, (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance⟩

private theorem moranScaledPathProbability_eq_map (n : ℕ)
    (v : Fin (n + moranOffset θA θB ρ σ) → Fin KA × Fin KB) :
    (moranScaledPathProbability hθA hθB hρ hπA0 hπB0 hπA hπB i₀ σ n v : Measure _) =
      ((moranChain hθA hθB hρ hπA0 hπB0 hπA hπB i₀ σ n).pathLaw v).map
        (fun w => vecPath (((n + moranOffset θA θB ρ σ : ℕ) : ℝ)^2)
          (fun k => moranFreq _ (w k))) := by
  classical
  simp only [moranScaledPathProbability, vecLaw, mixLaw, apply_ite ENNReal.ofReal,
    ENNReal.ofReal_one, ENNReal.ofReal_zero, ite_smul, one_smul, zero_smul, Fintype.sum_ite_eq']
  rfl

theorem moranGridTransition_tendsto_of_path
    (v : ∀ n, Fin (n + moranOffset θA θB ρ σ) → Fin KA × Fin KB)
    {P : ProbabilityMeasure C(ℝ≥0, Fin KA × Fin KB → ℝ)}
    (hP : Tendsto (fun n => moranScaledPathProbability hθA hθB hρ hπA0 hπB0 hπA hπB i₀ σ n (v n))
      atTop (𝓝 P)) (t : ℝ≥0) :
    Tendsto (fun n => moranGridTransition hθA hθB hρ hπA0 hπB0 hπA hπB i₀ σ t n (v n))
      atTop (𝓝 (P.map (fun w => w t))) := by
  let G := Fin KA × Fin KB
  let M (n : ℕ) := n + moranOffset θA θB ρ σ
  let τ (n : ℕ) := (M n : ℝ)^2
  let Cn := fun n => moranChain hθA hθB hρ hπA0 hπB0 hπA hπB i₀ σ n
  let Q (n : ℕ) := (Cn n).pathLaw (v n)
  let A (n : ℕ) := moranScaledPathProbability hθA hθB hρ hπA0 hπB0 hπA hπB i₀ σ n (v n)
  let B (n : ℕ) := moranGridTransition hθA hθB hρ hπA0 hπB0 hπA hπB i₀ σ t n (v n)
  let E (w : C(ℝ≥0, G → ℝ)) := w t
  have hE : Continuous E := continuous_eval_const t
  have hWeak := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous A P hP hE
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro f
  have hTest := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hWeak f
  have hU := isCompact_gameteSimplex.uniformContinuousOn_of_continuous
    (f.continuous.continuousOn (s := gameteSimplex KA KB))
  rw [Metric.uniformContinuousOn_iff_le] at hU
  have hδ : Tendsto (fun n => 1 / (M n : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat _)
  have hDiff : Tendsto (fun n => (∫ x, f x ∂(A n |>.map E : Measure (G → ℝ))) -
      (∫ x, f x ∂(B n : Measure (G → ℝ)))) atTop (𝓝 0) := by
    refine tendsto_zero_of_forall_eventually_abs_le 1 fun ε hε => ?_
    obtain ⟨d, hd, hF⟩ := hU ε hε
    filter_upwards [hδ.eventually (ge_mem_nhds hd)] with n hn
    let F (w : ℕ → Fin (M n) → G) := vecPath (τ n) (fun j => moranFreq _ (w j)) t
    let H (w : ℕ → Fin (M n) → G) := moranFreq _ (w ⌈τ n * (t : ℝ)⌉₊)
    have hFm : Measurable F := hE.measurable.comp (measurable_vecPath (moranFreq _) (τ n))
    have hHm : Measurable H :=
      (measurable_of_finite (moranFreq (M n))).comp (measurable_pi_apply ⌈τ n * (t : ℝ)⌉₊)
    have hA : (A n |>.map E : Measure (G → ℝ)) = (Q n).map F := by
      rw [ProbabilityMeasure.toMeasure_map, moranScaledPathProbability_eq_map,
        Measure.map_map hE.measurable (measurable_vecPath (moranFreq _) (τ n))]
      rfl
    have hB : (B n : Measure (G → ℝ)) = (Q n).map H := rfl
    rw [hA, hB, integral_map hFm.aemeasurable f.continuous.aestronglyMeasurable,
      integral_map hHm.aemeasurable f.continuous.aestronglyMeasurable]
    have hIF : Integrable (fun w => f (F w)) (Q n) :=
      Integrable.of_bound (f.continuous.measurable.comp hFm).aestronglyMeasurable ‖f‖
        (ae_of_all _ fun _ => f.norm_coe_le_norm _)
    have hIH : Integrable (fun w => f (H w)) (Q n) :=
      Integrable.of_bound (f.continuous.measurable.comp hHm).aestronglyMeasurable ‖f‖
        (ae_of_all _ fun _ => f.norm_coe_le_norm _)
    rw [← integral_sub hIF hIH]
    refine (abs_integral_le_integral_abs).trans ?_
    calc
      _ ≤ ∫ _w, ε ∂Q n := by
        apply integral_mono_ae (hIF.sub hIH).abs (integrable_const ε)
        filter_upwards [ae_transition_ne_zero (Cn n) (v n)] with w hw
        have hN : 0 < M n := moranOffset_pos θA θB ρ σ n
        have hM (j : ℕ) : moranFreq (M n) (w j) ∈ gameteSimplex KA KB :=
          moranFreq_mem_gameteSimplex hN _
        have hS : Convex ℝ (gameteSimplex KA KB) := by
          intro x hx y hy a b ha hb hab
          refine ⟨fun g => ?_, ?_⟩
          · exact add_nonneg (mul_nonneg ha (hx.1 g)) (mul_nonneg hb (hy.1 g))
          · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
              ← Finset.mul_sum, hx.2, hy.2, mul_one, hab]
        have hFK : F w ∈ gameteSimplex KA KB := by
          rw [show F w = vint (fun j => moranFreq (M n) (w j)) (τ n * t) from rfl]
          exact vint_mem hS hM _
        have hDist : dist (F w) (H w) ≤ 1 / (M n : ℝ) := by
          exact dist_vint_ceil_le (a := fun j => moranFreq (M n) (w j))
            (u := τ n * (t : ℝ)) (by positivity) fun j _ => by
            apply (dist_pi_le_iff (by positivity)).2
            intro g
            rw [Real.dist_eq]
            exact moranChain_step hθA hθB hρ hπA0 hπB0 hπA hπB i₀ σ n (hw j) g
        change |f (F w) - f (H w)| ≤ ε
        simpa only [Real.dist_eq] using hF _ hFK (H w) (hM _) (hDist.trans hn)
      _ = 1 * ε := by rw [integral_const, probReal_univ, smul_eq_mul]
  have h := hTest.sub hDiff
  simpa only [sub_sub_cancel, sub_zero] using h

end Rhone.Diffusion
