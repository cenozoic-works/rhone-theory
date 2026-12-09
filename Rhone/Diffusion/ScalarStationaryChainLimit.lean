/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Diffusion.VectorChainLimit

/-!
# Stationary scalar martingale laws from chain moment bounds
-/

@[expose] public section

namespace Rhone.Diffusion

open MeasureTheory Filter Topology Set MarkovChain Analysis Probability
open scoped NNReal BoundedContinuousFunction

variable {Sₙ : ℕ → Type*} [∀ n, Fintype (Sₙ n)]
  [∀ n, MeasurableSpace (Sₙ n)] [∀ n, DiscreteMeasurableSpace (Sₙ n)]

theorem exists_stationary_scalar_martingale_limit
    (C : ∀ n, FinChain (Sₙ n)) [∀ n, Nonempty (Sₙ n)]
    (y : ∀ n, Sₙ n → ℝ) (τ : ℕ → ℝ)
    (hy01 : ∀ n z, y n z ∈ Icc (0 : ℝ) 1)
    (hτ : Tendsto τ atTop atTop)
    (c : ℝ) (e : ℕ → ℝ)
    (hβ : ∀ᶠ n in atTop, ∀ z,
      |(C n).expect (y n) z - y n z| ≤ c / τ n)
    (hv : ∀ᶠ n in atTop, ∀ z,
      (C n).expect (fun w => (y n w - y n z) ^ 2) z ≤ c / τ n)
    (hq : ∀ᶠ n in atTop, ∀ z,
      (C n).expect (fun w => (y n w - y n z) ^ 4) z ≤ e n / τ n)
    (he : Tendsto e atTop (𝓝 0))
    {A : (ℝ → ℝ) → ℝ → ℝ} {D : Set (ℝ → ℝ)}
    (hA : GeneratorLimit C τ y A D)
    (hD : ∀ f ∈ D, Continuous f ∧ Continuous (A f)) :
    ∃ P : Measure C(ℝ≥0, ℝ), IsProbabilityMeasure P ∧
      (∀ᵐ w ∂P, ∀ t, w t ∈ Icc (0 : ℝ) 1) ∧
      (∀ f ∈ D, ∀ s t : ℝ≥0, s ≤ t →
        ∀ (k : ℕ) (r : Fin k → ℝ≥0), (∀ j, r j ≤ s) →
        ∀ h : (Fin k → ℝ) →ᵇ ℝ,
          ∫ w, (f (w t) - f (w s) -
            ∫ u in (s : ℝ)..t, A f (w u.toNNReal)) *
              h (fun j => w (r j)) ∂P = 0) ∧
      ∀ t : ℝ≥0, P.map (fun w => w t) = P.map (fun w => w 0) := by
  classical
  choose π hπ0 hπ1 hπs using fun n => exists_stationary_dist (C n)
  let μ : ℕ → ProbabilityMeasure C(ℝ≥0, ℝ) := fun n =>
    ⟨(mixLaw (C n) (π n)).map (fun ω => rescaledPath (τ n) (fun m => y n (ω m))), by
      have := isProbabilityMeasure_mixLaw (C n) (hπ0 n) (hπ1 n)
      infer_instance⟩
  have hmean (n : ℕ) (Φ : C(ℝ≥0, ℝ) →ᵇ ℝ) :
      ∫ w, Φ w ∂(μ n : Measure C(ℝ≥0, ℝ)) =
        ∑ x, π n x * ∫ ω, Φ (rescaledPath (τ n) (fun m => y n (ω m)))
          ∂(C n).pathLaw x := by
    change ∫ w, Φ w ∂((mixLaw (C n) (π n)).map
      (fun ω => rescaledPath (τ n) (fun m => y n (ω m)))) = _
    rw [integral_map (measurable_rescaledPath (y n) (τ n)).aemeasurable
      Φ.continuous.aestronglyMeasurable]
    exact integral_mixLaw (C n) (hπ0 n) fun x => Integrable.of_bound
      ((Φ.continuous.measurable.comp (measurable_rescaledPath (y n) (τ n))).aestronglyMeasurable)
      ‖Φ‖ (Eventually.of_forall fun ω => Φ.norm_coe_le_norm _)
  have htight : IsTightMeasureSet
      {((v : ProbabilityMeasure C(ℝ≥0, ℝ)) : Measure C(ℝ≥0, ℝ)) | v ∈ range μ} := by
    rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
    intro ε hε
    obtain ⟨δ, hδ, hδn⟩ := exists_unitModulus_of_drift C y τ hy01 hτ c e hβ hv hq he hε.ne'
    have hcompact := isCompact_unitModulusSet hδ
    refine ⟨unitModulusSet δ, hcompact, ?_⟩
    rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
    change ((mixLaw (C n) (π n)).map
      (fun ω => rescaledPath (τ n) (fun m => y n (ω m)))) (unitModulusSet δ)ᶜ ≤ ε
    rw [Measure.map_apply (measurable_rescaledPath (y n) (τ n))
      hcompact.isClosed.measurableSet.compl, mixLaw, Measure.coe_finsetSum, Finset.sum_apply]
    have hx (x : Sₙ n) : (C n).pathLaw x
        ((fun ω => rescaledPath (τ n) (fun m => y n (ω m))) ⁻¹' (unitModulusSet δ)ᶜ) ≤ ε := by
      change (C n).pathLaw x
        {ω | ¬ UnitModulus δ (rescaledPath (τ n) (fun m => y n (ω m)))} ≤ ε
      exact hδn n x
    calc
      ∑ x, (ENNReal.ofReal (π n x) • (C n).pathLaw x)
          ((fun ω => rescaledPath (τ n) (fun m => y n (ω m))) ⁻¹' (unitModulusSet δ)ᶜ)
          ≤ ∑ x, ENNReal.ofReal (π n x) * ε := by
        refine Finset.sum_le_sum fun x _ => ?_
        rw [Measure.smul_apply, smul_eq_mul]
        gcongr
        exact hx x
      _ = ε := by
        rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg (fun x _ => hπ0 n x),
          hπ1 n, ENNReal.ofReal_one, one_mul]
  have hcomp := isCompact_closure_of_isTightMeasureSet (E := C(ℝ≥0, ℝ)) (S := range μ) htight
  obtain ⟨Q, -, hQ⟩ := hcomp.exists_mapClusterPt (f := atTop) (u := μ)
    (tendsto_principal.2 (Eventually.of_forall fun n => subset_closure ⟨n, rfl⟩))
  have huniform (u : ∀ n, Sₙ n → ℝ)
      (hu : ∀ x : (∀ n, Sₙ n), Tendsto (fun n => u n (x n)) atTop (𝓝 0)) :
      ∀ ε > 0, ∀ᶠ n in atTop, ∀ z : Sₙ n, |u n z| ≤ ε := by
    choose x hxmem hx using fun n =>
      Finset.exists_max_image Finset.univ (fun z : Sₙ n => |u n z|) Finset.univ_nonempty
    have hlim : Tendsto (fun n => |u n (x n)|) atTop (𝓝 0) := by simpa using (hu x).abs
    intro ε hε
    filter_upwards [hlim.eventually (ge_mem_nhds hε)] with n hn z
    exact (hx n z (Finset.mem_univ z)).trans hn
  have hmem_t : ∀ t : ℝ≥0, ∀ᵐ w ∂(Q : Measure C(ℝ≥0, ℝ)), w t ∈ Icc (0 : ℝ) 1 := by
    intro t
    have hcont : Continuous fun w : C(ℝ≥0, ℝ) => min 1 |w t - clampUnit (w t)| :=
      continuous_const.min (((continuous_eval_const t).sub
        (continuous_clampUnit.comp (continuous_eval_const t))).abs)
    have hnn : ∀ w : C(ℝ≥0, ℝ), 0 ≤ min 1 |w t - clampUnit (w t)| :=
      fun w => le_min zero_le_one (abs_nonneg _)
    obtain ⟨Φ, hΦ⟩ : ∃ Φ : C(ℝ≥0, ℝ) →ᵇ ℝ, ∀ w, Φ w = min 1 |w t - clampUnit (w t)| :=
      ⟨BoundedContinuousFunction.ofNormedAddCommGroup _ hcont 1
        (fun w => by rw [Real.norm_eq_abs, abs_of_nonneg (hnn w)]; exact min_le_left _ _),
        fun w => rfl⟩
    have hlim : Tendsto (fun n => ∫ w, Φ w ∂(μ n : Measure C(ℝ≥0, ℝ))) atTop (𝓝 0) := by
      refine tendsto_const_nhds.congr fun n => ?_
      rw [hmean]
      symm
      refine Finset.sum_eq_zero fun x _ => ?_
      rw [integral_eq_zero_of_ae (Eventually.of_forall fun ω => ?_), mul_zero]
      change Φ (rescaledPath (τ n) (fun m => y n (ω m))) = 0
      rw [hΦ, clampUnit_of_mem (rescaledPath_mem_Icc (fun m => hy01 n (ω m)) _ t),
        sub_self, abs_zero, min_eq_right zero_le_one]
    filter_upwards [ae_eq_zero_of_mapClusterPt hQ Φ (fun w => by rw [hΦ]; exact hnn w) hlim]
      with w hw
    rw [hΦ] at hw
    have habs : |w t - clampUnit (w t)| = 0 := by
      rcases le_total 1 |w t - clampUnit (w t)| with h1 | h1
      · rw [min_eq_left h1] at hw
        exact absurd hw one_ne_zero
      · rwa [min_eq_right h1] at hw
    rw [abs_eq_zero, sub_eq_zero] at habs
    rw [habs]
    exact clampUnit_mem _
  have hmem : ∀ᵐ w ∂(Q : Measure C(ℝ≥0, ℝ)), ∀ t, w t ∈ Icc (0 : ℝ) 1 := by
    obtain ⟨u, hu⟩ := TopologicalSpace.exists_dense_seq ℝ≥0
    filter_upwards [ae_all_iff.2 (fun i => hmem_t (u i))] with w hw t
    have hcl : IsClosed {v : ℝ≥0 | w v ∈ Icc (0 : ℝ) 1} := isClosed_Icc.preimage w.continuous
    have hsub : closure (range u) ⊆ {v : ℝ≥0 | w v ∈ Icc (0 : ℝ) 1} :=
      closure_minimal (range_subset_iff.2 hw) hcl
    exact hsub (by rw [hu.closure_range]; exact mem_univ t)
  refine ⟨(Q : Measure C(ℝ≥0, ℝ)), inferInstance, hmem, ?_, ?_⟩
  · intro f hfD s t hst k r hr h
    obtain ⟨hf, hg⟩ := hD f hfD
    let u : ∀ n, Sₙ n → ℝ := fun n x =>
      ∫ ω, martingaleTest f (A f) s t r h
        (rescaledPath (τ n) (fun m => y n (ω m))) ∂(C n).pathLaw x
    have hu : ∀ x : (∀ n, Sₙ n), Tendsto (fun n => u n (x n)) atTop (𝓝 0) :=
      fun x => tendsto_integral_martingaleTest C y τ x hy01 hτ e hq he hA hfD hf hg hst r hr h
    have hlim : Tendsto (fun n => ∫ w, martingaleTestBCF hf hg s t r h w
        ∂(μ n : Measure C(ℝ≥0, ℝ))) atTop (𝓝 0) := by
      refine tendsto_zero_of_forall_eventually_abs_le 1 fun ε hε => ?_
      filter_upwards [huniform u hu ε hε] with n hn
      rw [hmean]
      change |∑ x, π n x * u n x| ≤ 1 * ε
      calc
        _ ≤ ∑ x, |π n x * u n x| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ x, π n x * ε := Finset.sum_le_sum fun x _ => by
          rw [abs_mul, abs_of_nonneg (hπ0 n x)]
          exact mul_le_mul_of_nonneg_left (hn x) (hπ0 n x)
        _ = 1 * ε := by rw [← Finset.sum_mul, hπ1 n]
    have h0 := integral_eq_zero_of_mapClusterPt hQ _ hlim
    rw [← h0]
    refine integral_congr_ae ?_
    filter_upwards [hmem] with w hw
    have hc : ∀ v, clampUnit (w v) = w v := fun v => clampUnit_of_mem (hw v)
    rw [martingaleTestBCF_apply]
    unfold martingaleTest
    simp only [hc]
  · intro t
    refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun Fb => ?_
    rw [integral_map (continuous_eval_const t).measurable.aemeasurable
        Fb.continuous.aestronglyMeasurable,
      integral_map (continuous_eval_const 0).measurable.aemeasurable
        Fb.continuous.aestronglyMeasurable]
    have hcont : Continuous fun w : C(ℝ≥0, ℝ) => Fb (w t) - Fb (w 0) :=
      (Fb.continuous.comp (continuous_eval_const t)).sub
        (Fb.continuous.comp (continuous_eval_const 0))
    have hbd : ∀ w : C(ℝ≥0, ℝ), ‖Fb (w t) - Fb (w 0)‖ ≤ 2 * ‖Fb‖ :=
      fun w => (norm_sub_le _ _).trans (by
        linarith [Fb.norm_coe_le_norm (w t), Fb.norm_coe_le_norm (w 0)])
    obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : C(ℝ≥0, ℝ) →ᵇ ℝ, ∀ w, Ψ w = Fb (w t) - Fb (w 0) :=
      ⟨BoundedContinuousFunction.ofNormedAddCommGroup _ hcont (2 * ‖Fb‖) hbd, fun w => rfl⟩
    have hFu := isCompact_Icc.uniformContinuousOn_of_continuous
      (Fb.continuous.continuousOn (s := Icc (0 : ℝ) 1))
    rw [Metric.uniformContinuousOn_iff_le] at hFu
    have hlim : Tendsto (fun n => ∫ w, Ψ w ∂(μ n : Measure C(ℝ≥0, ℝ))) atTop (𝓝 0) := by
      refine tendsto_zero_of_forall_eventually_abs_le 2 fun ε hε => ?_
      obtain ⟨η, hη, hFη⟩ := hFu ε hε
      let K : ℝ := 2 * ‖Fb‖ / η ^ 4
      have hK : 0 ≤ K := by dsimp [K]; positivity
      have htail : Tendsto (fun n => K * (e n / τ n)) atTop (𝓝 0) := by
        have hi : Tendsto (fun n => (τ n)⁻¹) atTop (𝓝 (0 : ℝ)) := tendsto_inv_atTop_zero.comp hτ
        simpa only [div_eq_mul_inv, mul_zero] using tendsto_const_nhds.mul (he.mul hi)
      filter_upwards [hq, hτ.eventually_ge_atTop 1,
        htail.eventually (ge_mem_nhds hε)] with n hn hτ1 htailn
      have hτ0 : 0 < τ n := by linarith
      let m : ℕ := ⌊τ n * (t : ℝ)⌋₊
      let H : Sₙ n → ℝ := fun z => Fb (y n z)
      have hzero (ω : ℕ → Sₙ n) :
          rescaledPath (τ n) (fun l => y n (ω l)) 0 = y n (ω 0) := by
        rw [rescaledPath_apply, NNReal.coe_zero, mul_zero, interpolate_of_nonpos _ le_rfl]
      have hInt (x : Sₙ n) : Integrable
          (fun ω => Fb (rescaledPath (τ n) (fun l => y n (ω l)) t)) ((C n).pathLaw x) :=
        Integrable.of_bound
          ((Fb.continuous.measurable.comp ((continuous_eval_const t).measurable.comp
            (measurable_rescaledPath (y n) (τ n)))).aestronglyMeasurable)
          ‖Fb‖ (Eventually.of_forall fun ω => Fb.norm_coe_le_norm _)
      have hIm (x : Sₙ n) : Integrable (fun ω => Fb (y n (ω m))) ((C n).pathLaw x) :=
        (C n).integrable_eval H m x
      have hI0 (x : Sₙ n) : Integrable (fun ω => Fb (y n (ω 0))) ((C n).pathLaw x) :=
        (C n).integrable_eval H 0 x
      have hExact (x : Sₙ n) :
          (∫ ω, Ψ (rescaledPath (τ n) (fun l => y n (ω l))) ∂(C n).pathLaw x) =
            (∫ ω, (Fb (rescaledPath (τ n) (fun l => y n (ω l)) t) -
              Fb (y n (ω m))) ∂(C n).pathLaw x) +
                (C n).expectN m H x - H x := by
        have hm := (C n).integral_eval m H x
        have h0 := (C n).integral_eval 0 H x
        rw [FinChain.expectN_zero] at h0
        simp_rw [hΨ, hzero]
        rw [integral_sub (hInt x) (hI0 x), integral_sub (hInt x) (hIm x), hm, h0]
        ring
      have hμeq : (∫ w, Ψ w ∂(μ n : Measure C(ℝ≥0, ℝ))) =
          ∑ x, π n x * (∫ ω,
            (Fb (rescaledPath (τ n) (fun l => y n (ω l)) t) - Fb (y n (ω m)))
              ∂(C n).pathLaw x) := by
        rw [hmean]
        simp_rw [hExact]
        simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
        rw [sum_mul_expectN (C n) (hπs n)]
        ring
      have hPoint (ω : ℕ → Sₙ n) :
          |Fb (rescaledPath (τ n) (fun l => y n (ω l)) t) - Fb (y n (ω m))| ≤
            ε + K * (y n (ω (m + 1)) - y n (ω m)) ^ 4 := by
        have hu : 0 ≤ τ n * (t : ℝ) := mul_nonneg hτ0.le t.2
        have hθ0 : 0 ≤ τ n * (t : ℝ) - m := sub_nonneg.mpr (Nat.floor_le hu)
        have hθ1 : τ n * (t : ℝ) - m ≤ 1 := by
          have := Nat.lt_floor_add_one (τ n * (t : ℝ))
          dsimp [m]
          linarith
        have hd : |rescaledPath (τ n) (fun l => y n (ω l)) t - y n (ω m)| ≤
            |y n (ω (m + 1)) - y n (ω m)| := by
          rw [rescaledPath_apply, interpolate_eq_floor _ hu]
          change |y n (ω m) + (τ n * (t : ℝ) - m) *
            (y n (ω (m + 1)) - y n (ω m)) - y n (ω m)| ≤ _
          rw [add_sub_cancel_left, abs_mul, abs_of_nonneg hθ0]
          exact mul_le_of_le_one_left (abs_nonneg _) hθ1
        by_cases hgood : |y n (ω (m + 1)) - y n (ω m)| ≤ η
        · have hsmall := hFη _ (rescaledPath_mem_Icc (fun l => hy01 n (ω l)) _ t)
            _ (hy01 n (ω m)) (by rw [Real.dist_eq]; exact hd.trans hgood)
          rw [Real.dist_eq] at hsmall
          exact hsmall.trans (le_add_of_nonneg_right (mul_nonneg hK (by positivity)))
        · have hη4 : 0 < η ^ 4 := by positivity
          have hp : η ^ 4 ≤ (y n (ω (m + 1)) - y n (ω m)) ^ 4 := by
            have hh := pow_le_pow_left₀ hη.le (not_le.mp hgood).le 4
            have hnn : 0 ≤ (y n (ω (m + 1)) - y n (ω m)) ^ 4 := by positivity
            simpa only [pow_abs, abs_of_nonneg hnn] using hh
          have hratio : 1 ≤ (y n (ω (m + 1)) - y n (ω m)) ^ 4 / η ^ 4 := by
            apply (le_div_iff₀ hη4).mpr
            simpa using hp
          calc
            _ ≤ 2 * ‖Fb‖ := by
              rw [← Real.norm_eq_abs]
              exact (norm_sub_le _ _).trans (by
                linarith [Fb.norm_coe_le_norm (rescaledPath (τ n) (fun l => y n (ω l)) t),
                  Fb.norm_coe_le_norm (y n (ω m))])
            _ ≤ (2 * ‖Fb‖) * ((y n (ω (m + 1)) - y n (ω m)) ^ 4 / η ^ 4) := by
              simpa using mul_le_mul_of_nonneg_left hratio (by positivity : 0 ≤ 2 * ‖Fb‖)
            _ = K * (y n (ω (m + 1)) - y n (ω m)) ^ 4 := by dsimp [K]; ring
            _ ≤ ε + K * (y n (ω (m + 1)) - y n (ω m)) ^ 4 :=
              le_add_of_nonneg_left hε.le
      have hBound (x : Sₙ n) :
          |∫ ω, (Fb (rescaledPath (τ n) (fun l => y n (ω l)) t) - Fb (y n (ω m)))
            ∂(C n).pathLaw x| ≤ ε + K * (e n / τ n) := by
        have hJ := (C n).integrable_step_pow_four (y n) x m
        have hJbound := (C n).integral_step_pow_four_le (y n) hn x m
        calc
          _ ≤ ∫ ω, |Fb (rescaledPath (τ n) (fun l => y n (ω l)) t) - Fb (y n (ω m))|
              ∂(C n).pathLaw x := abs_integral_le_integral_abs
          _ ≤ ∫ ω, (ε + K * (y n (ω (m + 1)) - y n (ω m)) ^ 4)
              ∂(C n).pathLaw x := by
            apply integral_mono
            · exact ((hInt x).sub (hIm x)).abs
            · exact (integrable_const ε).add (hJ.const_mul K)
            · exact hPoint
          _ = ε + K * (∫ ω, (y n (ω (m + 1)) - y n (ω m)) ^ 4
              ∂(C n).pathLaw x) := by
            rw [integral_add (integrable_const ε) (hJ.const_mul K), integral_const,
              integral_const_mul]
            simp
          _ ≤ ε + K * (e n / τ n) :=
            add_le_add le_rfl (mul_le_mul_of_nonneg_left hJbound hK)
      rw [hμeq]
      calc
        _ ≤ ∑ x, |π n x * (∫ ω,
            (Fb (rescaledPath (τ n) (fun l => y n (ω l)) t) - Fb (y n (ω m)))
              ∂(C n).pathLaw x)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ x, π n x * (ε + K * (e n / τ n)) := Finset.sum_le_sum fun x _ => by
          rw [abs_mul, abs_of_nonneg (hπ0 n x)]
          exact mul_le_mul_of_nonneg_left (hBound x) (hπ0 n x)
        _ = ε + K * (e n / τ n) := by rw [← Finset.sum_mul, hπ1 n, one_mul]
        _ ≤ 2 * ε := by linarith
    have h0 := integral_eq_zero_of_mapClusterPt hQ Ψ hlim
    have hi : Integrable (fun w : C(ℝ≥0, ℝ) => Fb (w t)) (Q : Measure C(ℝ≥0, ℝ)) :=
      (Fb.compContinuous ⟨fun w : C(ℝ≥0, ℝ) => w t, continuous_eval_const t⟩).integrable _
    have hi0 : Integrable (fun w : C(ℝ≥0, ℝ) => Fb (w 0)) (Q : Measure C(ℝ≥0, ℝ)) :=
      (Fb.compContinuous ⟨fun w : C(ℝ≥0, ℝ) => w 0, continuous_eval_const 0⟩).integrable _
    simp_rw [hΨ] at h0
    rw [integral_sub hi hi0, sub_eq_zero] at h0
    exact h0

end Rhone.Diffusion
