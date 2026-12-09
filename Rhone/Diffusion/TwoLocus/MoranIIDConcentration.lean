/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Diffusion.TwoLocus.MoranIIDInitialization
public import Mathlib.Probability.Kernel.MeasurableIntegral

/-! # Empirical frequency concentration for independent Moran initialization -/

@[expose] public section

namespace Rhone.Diffusion

open MeasureTheory ProbabilityTheory Set Finset Filter Topology
open scoped ENNReal BoundedContinuousFunction

variable {N KA KB : ℕ}

theorem moranSamplePopulation_freq_sq_deviation_le
    (hN : 0 < N) (x : gameteSimplex KA KB) (g : Fin KA × Fin KB) :
    (∫ v, (moranFreq N v g - x.val g) ^ 2 ∂moranSamplePopulation N x) ≤ 1 / (N : ℝ) := by
  classical
  let ν : Measure (MoranPopulation N KA KB) := moranSamplePopulation N x
  let p := x.val g
  have hp0 : 0 ≤ p := x.property.1 g
  have hp1 : p ≤ 1 := by
    calc
      _ ≤ ∑ j, x.val j := single_le_sum (fun j _ => x.property.1 j) (Finset.mem_univ g)
      _ = _ := x.property.2
  let I (j : Fin N) (v : MoranPopulation N KA KB) : ℝ := if v j = g then 1 else 0
  let Z (j : Fin N) (v : MoranPopulation N KA KB) : ℝ := I j v - p
  let v₀ : MoranPopulation N KA KB := fun _ => g
  have hmeas (A : Set (MoranPopulation N KA KB)) : MeasurableSet A := MeasurableSet.of_discrete
  have hI (j : Fin N) : integral ν (I j) = p := by
    have hfun : I j = (moranMatch {j} v₀).indicator 1 := by
      ext v
      simp [I, moranMatch, v₀, Set.indicator]
    rw [hfun, integral_indicator_one (hmeas _)]
    change (moranSamplePopulation N x (moranMatch {j} v₀)).toReal = p
    rw [moranSamplePopulation_match, Finset.prod_singleton, ENNReal.toReal_ofReal hp0]
  have hIJ (j k : Fin N) (hjk : j ≠ k) : integral ν (fun v => I j v * I k v) = p ^ 2 := by
    have hfun : (fun v => I j v * I k v) = (moranMatch {j, k} v₀).indicator 1 := by
      ext v
      by_cases hj : v j = g <;> by_cases hk : v k = g <;>
        simp [I, moranMatch, v₀, Set.indicator, hj, hk]
    rw [hfun, integral_indicator_one (hmeas _)]
    change (moranSamplePopulation N x (moranMatch {j, k} v₀)).toReal = p ^ 2
    rw [moranSamplePopulation_match, Finset.prod_insert (by simpa only [Finset.mem_singleton]),
      Finset.prod_singleton, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal hp0, pow_two]
  have hOff (j k : Fin N) (hjk : j ≠ k) : integral ν (fun v => Z j v * Z k v) = 0 := by
    have hfun : (fun v => Z j v * Z k v) =
        fun v => I j v * I k v - p * I j v - p * I k v + p ^ 2 := by
      ext v
      dsimp only [Z]
      ring
    rw [hfun, integral_add Integrable.of_finite Integrable.of_finite,
      integral_sub Integrable.of_finite Integrable.of_finite,
      integral_sub Integrable.of_finite Integrable.of_finite, integral_const_mul,
      integral_const_mul, hIJ j k hjk, hI j, hI k, integral_const]
    simp only [probReal_univ, one_smul]
    ring
  have hDiag (j : Fin N) : integral ν (fun v => Z j v * Z j v) ≤ 1 := by
    have hdom (v : MoranPopulation N KA KB) : Z j v * Z j v ≤ 1 := by
      unfold Z I
      split_ifs <;> nlinarith
    have h := integral_mono Integrable.of_finite (integrable_const (μ := ν) (1 : ℝ)) hdom
    simpa only [integral_const, probReal_univ, one_smul] using h
  have hFreq (v : MoranPopulation N KA KB) :
      moranFreq N v g - p = (N : ℝ)⁻¹ * ∑ j, Z j v := by
    rw [moranFreq_eq_sum]
    have hn : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    simp only [Z, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, I]
    field_simp
  have hExpand :
      (fun v => (moranFreq N v g - p) ^ 2) =
        fun v => (N : ℝ)⁻¹ ^ 2 * ∑ j, ∑ k, Z j v * Z k v := by
    ext v
    rw [hFreq, mul_pow, pow_two (∑ j, Z j v), sum_mul]
    simp only [mul_sum]
  have hJ (j : Fin N) :
      (∫ v, ∑ k, Z j v * Z k v ∂ν) ≤ 1 := by
    rw [integral_finsetSum _ (fun _ _ => Integrable.of_finite)]
    rw [Finset.sum_eq_single j]
    · exact hDiag j
    · intro k _ hk
      exact hOff j k (Ne.symm hk)
    · simp
  change integral ν (fun v => (moranFreq N v g - p) ^ 2) ≤ _
  rw [hExpand, integral_const_mul, integral_finsetSum _ (fun _ _ => Integrable.of_finite)]
  calc
    _ ≤ (N : ℝ)⁻¹ ^ 2 * ∑ _j : Fin N, (1 : ℝ) :=
      mul_le_mul_of_nonneg_left (sum_le_sum (fun j _ => hJ j)) (by positivity)
    _ = _ := by
      simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      have hn : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
      field_simp

theorem moranSamplePopulation_freq_dist_sq_le (hN : 0 < N) (x : gameteSimplex KA KB) :
    (∫ v, dist (moranFreq N v) x.val ^ 2 ∂moranSamplePopulation N x) ≤
      (KA : ℝ) * (KB : ℝ) / (N : ℝ) := by
  classical
  let ν : Measure (MoranPopulation N KA KB) := moranSamplePopulation N x
  let F (v : MoranPopulation N KA KB) (g : Fin KA × Fin KB) := (moranFreq N v g - x.val g) ^ 2
  have he (v : MoranPopulation N KA KB) : dist (moranFreq N v) x.val ^ 2 ≤ ∑ g, F v g := by
    have hS : 0 ≤ ∑ g, F v g := sum_nonneg fun g _ => sq_nonneg _
    have hc : dist (moranFreq N v) x.val ≤ Real.sqrt (∑ g, F v g) := by
      apply (dist_pi_le_iff (Real.sqrt_nonneg _)).2
      intro g
      rw [Real.dist_eq]
      have hF : F v g ≤ ∑ g, F v g :=
        single_le_sum (f := F v) (fun g _ => sq_nonneg _) (Finset.mem_univ g)
      apply (sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).1
      rw [sq_abs, Real.sq_sqrt hS]
      exact hF
    exact ((sq_le_sq₀ dist_nonneg (Real.sqrt_nonneg _)).2 hc).trans_eq (Real.sq_sqrt hS)
  calc
    _ ≤ ∫ v, ∑ g, F v g ∂ν := integral_mono Integrable.of_finite Integrable.of_finite he
    _ = ∑ g, ∫ v, F v g ∂ν := integral_finsetSum _ (fun _ _ => Integrable.of_finite)
    _ ≤ ∑ _g : Fin KA × Fin KB, 1 / (N : ℝ) :=
      sum_le_sum fun g _ => moranSamplePopulation_freq_sq_deviation_le hN x g
    _ = _ := by simp [sum_const, nsmul_eq_mul, div_eq_mul_inv, mul_assoc]

theorem moranSamplePopulation_freq_tail_mul_le (hN : 0 < N) (x : gameteSimplex KA KB)
    {r : ℝ} (hr : 0 ≤ r) :
    r ^ 2 * (moranSamplePopulation N x).real {v | r ≤ dist (moranFreq N v) x.val} ≤
      (KA : ℝ) * (KB : ℝ) / (N : ℝ) := by
  let F (v : MoranPopulation N KA KB) := dist (moranFreq N v) x.val ^ 2
  have h : {v | r ≤ dist (moranFreq N v) x.val} = {v | r ^ 2 ≤ F v} := by
    ext v
    exact (sq_le_sq₀ hr dist_nonneg).symm
  rw [h]
  exact (mul_meas_ge_le_integral_of_nonneg
    (Filter.Eventually.of_forall fun v => sq_nonneg (dist (moranFreq N v) x.val))
    Integrable.of_finite _).trans (moranSamplePopulation_freq_dist_sq_le hN x)

theorem tendsto_integral_moranSamplePopulation_frequency
    (M : ℕ → ℕ) (hM0 : ∀ n, 0 < M n) (hM : Tendsto M atTop atTop)
    (x : gameteSimplex KA KB) (f : (Fin KA × Fin KB → ℝ) →ᵇ ℝ) :
    Tendsto (fun n => ∫ v, f (moranFreq (M n) v) ∂moranSamplePopulation (M n) x)
      atTop (𝓝 (f x.val)) := by
  have hU := isCompact_gameteSimplex.uniformContinuousOn_of_continuous
    (f.continuous.continuousOn (s := gameteSimplex KA KB))
  rw [Metric.uniformContinuousOn_iff_le] at hU
  have hzero : Tendsto (fun n => (∫ v, f (moranFreq (M n) v) ∂moranSamplePopulation (M n) x) -
      f x.val) atTop (𝓝 0) := by
    apply tendsto_zero_of_forall_eventually_abs_le 1
    intro ε hε
    obtain ⟨r, hr, hlocal⟩ := hU (ε / 2) (by positivity)
    have hcast : Tendsto (fun n => (M n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hM
    have htail : Tendsto (fun n => (2 * ‖f‖ * ((KA : ℝ) * (KB : ℝ) / r ^ 2)) / (M n : ℝ))
        atTop (𝓝 0) := tendsto_const_nhds.div_atTop hcast
    filter_upwards [htail.eventually (ge_mem_nhds (show 0 < ε / 2 by positivity))] with n hn
    let μ : Measure (MoranPopulation (M n) KA KB) := moranSamplePopulation (M n) x
    let A : Set (MoranPopulation (M n) KA KB) := {v | r ≤ dist (moranFreq (M n) v) x.val}
    have hμA : μ.real A ≤ ((KA : ℝ) * (KB : ℝ) / r ^ 2) / (M n : ℝ) := by
      have hh := moranSamplePopulation_freq_tail_mul_le (hM0 n) x hr.le
      change r ^ 2 * μ.real A ≤ (KA : ℝ) * (KB : ℝ) / (M n : ℝ) at hh
      apply (le_div_iff₀ (Nat.cast_pos.mpr (hM0 n) : (0 : ℝ) < (M n : ℝ))).2
      apply (le_div_iff₀ (sq_pos_of_pos hr)).2
      have ht := (le_div_iff₀ (Nat.cast_pos.mpr (hM0 n) : (0 : ℝ) < (M n : ℝ))).1 hh
      convert ht using 1
      ring
    have hsplit (v : MoranPopulation (M n) KA KB) :
        |f (moranFreq (M n) v) - f x.val| ≤ ε / 2 + A.indicator (fun _ => 2 * ‖f‖) v := by
      by_cases hv : v ∈ A
      · rw [indicator_of_mem hv]
        have hh := (abs_sub _ _).trans
          (add_le_add (f.norm_coe_le_norm (moranFreq (M n) v)) (f.norm_coe_le_norm x.val))
        linarith
      · rw [indicator_of_notMem hv, add_zero]
        have hv' : dist (moranFreq (M n) v) x.val ≤ r := le_of_not_ge hv
        simpa only [Real.dist_eq] using
          hlocal _ (moranFreq_mem_gameteSimplex (hM0 n) v) _ x.property hv'
    have hA : MeasurableSet A := MeasurableSet.of_discrete
    have hConst :
        (∫ v, ε / 2 + A.indicator (fun _ => 2 * ‖f‖) v ∂μ) = ε / 2 + (2 * ‖f‖) * μ.real A := by
      rw [integral_add (integrable_const _) Integrable.of_finite, integral_indicator hA,
        integral_const, setIntegral_const]
      simp only [probReal_univ, one_mul, smul_eq_mul, mul_comm (2 * ‖f‖)]
    rw [one_mul]
    change |(∫ v, f (moranFreq (M n) v) ∂μ) - f x.val| ≤ ε
    rw [← show (∫ _v, f x.val ∂μ) = f x.val by simp,
      ← integral_sub Integrable.of_finite (integrable_const _)]
    calc
      _ ≤ ∫ v, |f (moranFreq (M n) v) - f x.val| ∂μ := abs_integral_le_integral_abs
      _ ≤ ε / 2 + (2 * ‖f‖) * μ.real A := by
        rw [← hConst]
        exact integral_mono Integrable.of_finite Integrable.of_finite hsplit
      _ ≤ ε / 2 + (2 * ‖f‖ * ((KA : ℝ) * (KB : ℝ) / r ^ 2)) / (M n : ℝ) := by
        calc
          _ ≤ ε / 2 + (2 * ‖f‖) * (((KA : ℝ) * (KB : ℝ) / r ^ 2) / (M n : ℝ)) :=
            add_le_add le_rfl (mul_le_mul_of_nonneg_left hμA (by positivity))
          _ = _ := by ring
      _ ≤ _ := by linarith
  simpa only [sub_add_cancel, zero_add] using hzero.add (tendsto_const_nhds (x := f x.val))

theorem moranSamplePopulation_mixed_initial_tendsto
    (M : ℕ → ℕ) (hM0 : ∀ n, 0 < M n) (hM : Tendsto M atTop atTop)
    (π : ProbabilityMeasure (gameteSimplex KA KB)) :
    let η (n : ℕ) : ProbabilityMeasure (MoranPopulation (M n) KA KB) :=
      ⟨moranSamplePopulation (M n) ∘ₘ (π : Measure _), inferInstance⟩
    Tendsto (fun n => (η n).map (moranFreq (M n))) atTop (𝓝 (π.map Subtype.val)) := by
  intro η
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro f
  let F (n : ℕ) (x : gameteSimplex KA KB) :=
    ∫ v, f (moranFreq (M n) v) ∂moranSamplePopulation (M n) x
  let G (x : gameteSimplex KA KB) := f x.val
  have hMeas (n : ℕ) : AEStronglyMeasurable (F n) (π : Measure _) := by
    have hh : StronglyMeasurable (fun v : MoranPopulation (M n) KA KB => f (moranFreq (M n) v)) :=
      Measurable.of_discrete.stronglyMeasurable
    exact (hh.integral_kernel (κ := moranSamplePopulation (M n))).aestronglyMeasurable
  have hBound (n : ℕ) : ∀ᵐ x ∂(π : Measure _), ‖F n x‖ ≤ ‖f‖ := by
    filter_upwards [] with x
    have hh := norm_integral_le_of_norm_le_const (μ := moranSamplePopulation (M n) x)
      (f := fun v => f (moranFreq (M n) v)) (ae_of_all _ fun _ => f.norm_coe_le_norm _)
    simpa only [probReal_univ, mul_one] using hh
  have hLim : ∀ᵐ x ∂(π : Measure _), Tendsto (fun n => F n x) atTop (𝓝 (G x)) :=
    Eventually.of_forall fun x => tendsto_integral_moranSamplePopulation_frequency M hM0 hM x f
  have h := tendsto_integral_of_dominated_convergence (fun _ => ‖f‖)
    hMeas (integrable_const _) hBound hLim
  have hEq (n : ℕ) : (∫ y, f y ∂((η n).map (moranFreq (M n)) : Measure _)) =
      ∫ x, F n x ∂(π : Measure _) := by
    rw [ProbabilityMeasure.toMeasure_map, integral_map (measurable_of_finite _).aemeasurable
      f.continuous.aestronglyMeasurable]
    change (∫ v, f (moranFreq (M n) v) ∂moranSamplePopulation (M n) ∘ₘ (π : Measure _)) = _
    have hh : Integrable (fun v => f (moranFreq (M n) v))
        (moranSamplePopulation (M n) ∘ₘ (π : Measure _)) := Integrable.of_finite
    rw [Measure.comp_eq_comp_const_apply] at hh ⊢
    simpa only [Kernel.const_apply] using Kernel.integral_comp hh
  have hiGoal : (fun n => ∫ y, f y ∂((η n).map (moranFreq (M n)) : Measure _)) =
      fun n => ∫ x, F n x ∂(π : Measure _) := funext hEq
  rw [hiGoal, ProbabilityMeasure.toMeasure_map,
    integral_map measurable_subtype_coe.aemeasurable f.continuous.aestronglyMeasurable]
  exact h

end Rhone.Diffusion
