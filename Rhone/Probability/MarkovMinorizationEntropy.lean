/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
public import Mathlib.MeasureTheory.Measure.Sub
public import Mathlib.Analysis.SpecificLimits.Basic

/-! # Relative entropy under a common Markov transition component -/

@[expose] public section

namespace Rhone.Probability

open MeasureTheory InformationTheory ProbabilityTheory Set Filter
open scoped Topology
open scoped ENNReal NNReal

theorem klDiv_add_common_le {Ω : Type*} [MeasurableSpace Ω]
    (η μ ν : Measure Ω) [IsFiniteMeasure η] [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    klDiv (η + μ) (η + ν) ≤ klDiv μ ν := by
  by_cases hac : μ ≪ ν
  swap
  · rw [klDiv_of_not_ac hac]
    exact le_top
  let ξ := η + ν
  have hν : ν ≪ ξ := Measure.AbsolutelyContinuous.rfl.add_right' η
  have hμξ : η + μ ≪ ξ := Measure.AbsolutelyContinuous.rfl.add hac
  let f := μ.rnDeriv ν
  let a := η.rnDeriv ξ
  let b := ν.rnDeriv ξ
  have hf : Measurable (fun x => ENNReal.ofReal (klFun (f x).toReal)) := by
    exact (measurable_klFun.comp (Measure.measurable_rnDeriv μ ν).ennreal_toReal).ennreal_ofReal
  have hle : (fun x => ENNReal.ofReal (klFun ((η + μ).rnDeriv ξ x).toReal)) ≤ᵐ[ξ]
      (fun x => b x * ENNReal.ofReal (klFun (f x).toReal)) := by
    filter_upwards [Measure.rnDeriv_add' η μ ξ, Measure.rnDeriv_add' η ν ξ,
      Measure.rnDeriv_self ξ, Measure.rnDeriv_mul_rnDeriv (κ := ξ) hac,
      Measure.rnDeriv_ne_top η ξ, Measure.rnDeriv_ne_top ν ξ, Measure.rnDeriv_ne_top μ ξ]
      with x hNum hDen hOne hChain ha hb hμ
    have hD : (a x).toReal + (b x).toReal = 1 := by
      rw [← ENNReal.toReal_add ha hb]
      exact congrArg ENNReal.toReal (hDen.symm.trans hOne)
    have hN : ((η + μ).rnDeriv ξ x).toReal = (a x).toReal + (b x).toReal * (f x).toReal := by
      rw [hNum]
      change (a x + μ.rnDeriv ξ x).toReal = _
      rw [ENNReal.toReal_add ha hμ, ← hChain]
      simp only [Pi.mul_apply, ENNReal.toReal_mul]
      change (a x).toReal + (f x).toReal * (b x).toReal = _
      ring
    have hj := convexOn_klFun.2 (show (1 : ℝ) ∈ Ici 0 from zero_le_one)
      (show (f x).toReal ∈ Ici 0 from ENNReal.toReal_nonneg)
      (show 0 ≤ (a x).toReal from ENNReal.toReal_nonneg)
      (show 0 ≤ (b x).toReal from ENNReal.toReal_nonneg) hD
    simp only [smul_eq_mul, mul_one, klFun_one, mul_zero, zero_add] at hj
    change ENNReal.ofReal (klFun ((η + μ).rnDeriv ξ x).toReal) ≤ _
    rw [hN]
    refine (ENNReal.ofReal_le_ofReal hj).trans_eq ?_
    rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hb]
  calc
    _ = ∫⁻ x, ENNReal.ofReal (klFun ((η + μ).rnDeriv ξ x).toReal) ∂ξ :=
      klDiv_eq_lintegral_klFun_of_ac hμξ
    _ ≤ ∫⁻ x, b x * ENNReal.ofReal (klFun (f x).toReal) ∂ξ := lintegral_mono_ae hle
    _ = ∫⁻ x, ENNReal.ofReal (klFun (f x).toReal) ∂ν := lintegral_rnDeriv_mul hν hf.aemeasurable
    _ = _ := (klDiv_eq_lintegral_klFun_of_ac hac).symm

theorem exists_residual_kernel_of_uniform_minorization {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] {κ : Kernel X Y} [IsMarkovKernel κ]
    {η : Measure Y} [IsProbabilityMeasure η] {c : ℝ≥0} (hc : c < 1)
    (hκ : ∀ x, (c : ℝ≥0∞) • η ≤ κ x) :
    ∃ L : Kernel X Y, IsMarkovKernel L ∧
      ∀ (ζ : Measure X) [IsProbabilityMeasure ζ],
        κ ∘ₘ ζ = (c : ℝ≥0∞) • η + ((1 - c : ℝ≥0) : ℝ≥0∞) • (L ∘ₘ ζ) := by
  let A := (c : ℝ≥0∞) • η
  let d : ℝ≥0 := 1 - c
  have hd : (d : ℝ≥0∞) = 1 - (c : ℝ≥0∞) := by
    exact ENNReal.coe_sub
  have hd0 : (d : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast (tsub_pos_iff_lt.mpr hc : 0 < 1 - c).ne'
  let : IsFiniteMeasure A := ⟨by simp [A, Measure.smul_apply]⟩
  let L : Kernel X Y := ⟨fun x => (d : ℝ≥0∞)⁻¹ • (κ x - A), by
    apply Measure.measurable_of_measurable_coe
    intro B hB
    have hsub (x : X) : (κ x - A) B = κ x B - A B := Measure.sub_apply hB (hκ x)
    simp only [Measure.smul_apply, smul_eq_mul, hsub]
    exact measurable_const.mul ((κ.measurable_coe hB).sub measurable_const)⟩
  let : IsMarkovKernel L := ⟨fun x => ⟨by
    change ((d : ℝ≥0∞)⁻¹ • (κ x - A)) univ = 1
    rw [Measure.smul_apply, smul_eq_mul, Measure.sub_apply MeasurableSet.univ (hκ x), measure_univ]
    have hA : A univ = (c : ℝ≥0∞) := by simp [A, Measure.smul_apply]
    rw [hA, ← hd, ENNReal.inv_mul_cancel hd0 ENNReal.coe_ne_top]⟩⟩
  have hSplit (x : X) : κ x = A + (d : ℝ≥0∞) • L x := by
    change _ = A + (d : ℝ≥0∞) • ((d : ℝ≥0∞)⁻¹ • (κ x - A))
    rw [smul_smul, ENNReal.mul_inv_cancel hd0 ENNReal.coe_ne_top, one_smul, add_comm,
      Measure.sub_add_cancel_of_le (hκ x)]
  have hComp (ζ : Measure X) [IsProbabilityMeasure ζ] :
      κ ∘ₘ ζ = A + (d : ℝ≥0∞) • (L ∘ₘ ζ) := by
    ext B hB
    rw [Measure.bind_apply hB κ.aemeasurable, Measure.add_apply]
    change (∫⁻ a, κ a B ∂ζ) = A B + (d : ℝ≥0∞) * ((L ∘ₘ ζ) B)
    rw [Measure.bind_apply hB L.aemeasurable]
    simp_rw [hSplit, Measure.add_apply, Measure.smul_apply, smul_eq_mul]
    rw [lintegral_add_left measurable_const, lintegral_const_mul _ (L.measurable_coe hB)]
    simp only [lintegral_const, measure_univ, mul_one]
  exact ⟨L, inferInstance, hComp⟩

theorem klDiv_comp_le_of_uniform_minorization {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {κ : Kernel X Y} [IsMarkovKernel κ] {η : Measure Y} [IsProbabilityMeasure η]
    {c : ℝ≥0} (hc : c < 1) (hκ : ∀ x, (c : ℝ≥0∞) • η ≤ κ x)
    (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    klDiv (κ ∘ₘ μ) (κ ∘ₘ ν) ≤ ((1 - c : ℝ≥0) : ℝ≥0∞) * klDiv μ ν := by
  let A := (c : ℝ≥0∞) • η
  let d : ℝ≥0 := 1 - c
  let : IsFiniteMeasure A := ⟨by simp [A, Measure.smul_apply]⟩
  obtain ⟨L, hL, hComp⟩ := exists_residual_kernel_of_uniform_minorization hc hκ
  let : IsMarkovKernel L := hL
  have hFinite (ζ : Measure X) [IsProbabilityMeasure ζ] :
      IsFiniteMeasure ((d : ℝ≥0∞) • (L ∘ₘ ζ)) :=
    ⟨by simp [Measure.smul_apply]⟩
  let : IsFiniteMeasure ((d : ℝ≥0∞) • (L ∘ₘ μ)) := hFinite μ
  let : IsFiniteMeasure ((d : ℝ≥0∞) • (L ∘ₘ ν)) := hFinite ν
  calc
    _ = klDiv (A + (d : ℝ≥0∞) • (L ∘ₘ μ)) (A + (d : ℝ≥0∞) • (L ∘ₘ ν)) := by rw [hComp μ, hComp ν]
    _ ≤ klDiv ((d : ℝ≥0∞) • (L ∘ₘ μ)) ((d : ℝ≥0∞) • (L ∘ₘ ν)) := klDiv_add_common_le _ _ _
    _ = (d : ℝ≥0∞) * klDiv (L ∘ₘ μ) (L ∘ₘ ν) := klDiv_smul_same (μ := L ∘ₘ μ) (ν := L ∘ₘ ν) d
    _ ≤ _ := mul_le_mul_of_nonneg_left (klDiv_comp_right_le μ ν L) bot_le

theorem klDiv_comp_strict_of_invariant_uniform_minorization {X : Type*} [MeasurableSpace X]
    {κ : Kernel X X} [IsMarkovKernel κ] {η π μ : Measure X}
    [IsProbabilityMeasure η] [IsProbabilityMeasure π] [IsProbabilityMeasure μ]
    {c : ℝ≥0} (hc0 : 0 < c) (hc1 : c < 1) (hκ : ∀ x, (c : ℝ≥0∞) • η ≤ κ x)
    (hπ : κ ∘ₘ π = π) (hμ : μ ≠ π) (hfinite : klDiv μ π ≠ ∞) :
    klDiv (κ ∘ₘ μ) π < klDiv μ π := by
  have hD : klDiv μ π ≠ 0 := fun h => hμ (klDiv_eq_zero_iff.mp h)
  have hd : ((1 - c : ℝ≥0) : ℝ≥0∞) < 1 := by
    exact_mod_cast tsub_lt_self (show (0 : ℝ≥0) < 1 from zero_lt_one) hc0
  have hB := klDiv_comp_le_of_uniform_minorization hc1 hκ μ π
  rw [hπ] at hB
  apply hB.trans_lt
  rw [mul_comm]
  exact (ENNReal.mul_lt_mul_right hD hfinite hd).trans_eq (mul_one _)

private theorem isProbabilityMeasure_iterate_kernel_comp {X : Type*} [MeasurableSpace X]
    (κ : Kernel X X) [IsMarkovKernel κ] (μ : Measure X) [IsProbabilityMeasure μ] (n : ℕ) :
    IsProbabilityMeasure ((fun m => κ ∘ₘ m)^[n] μ) := by
  induction n with
  | zero => exact inferInstanceAs (IsProbabilityMeasure μ)
  | succ n ih =>
      let : IsProbabilityMeasure ((fun m => κ ∘ₘ m)^[n] μ) := ih
      rw [Function.iterate_succ_apply']
      infer_instance

theorem event_discrepancy_iterate_le_of_uniform_minorization {X : Type*} [MeasurableSpace X]
    {κ : Kernel X X} [IsMarkovKernel κ] {η : Measure X} [IsProbabilityMeasure η]
    {c : ℝ≥0} (hc : c < 1) (hκ : ∀ x, (c : ℝ≥0∞) • η ≤ κ x)
    (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (n : ℕ) (B : Set X) :
    |((fun m => κ ∘ₘ m)^[n] μ).real B - ((fun m => κ ∘ₘ m)^[n] ν).real B| ≤
      ((1 - c : ℝ≥0) : ℝ) ^ n := by
  obtain ⟨L, hL, hComp⟩ := exists_residual_kernel_of_uniform_minorization hc hκ
  let : IsMarkovKernel L := hL
  let F (m : Measure X) := κ ∘ₘ m
  let G (m : Measure X) := L ∘ₘ m
  let A := (c : ℝ≥0∞) • η
  let d : ℝ≥0 := 1 - c
  let : IsFiniteMeasure A := ⟨by simp [A, Measure.smul_apply]⟩
  have hScale (u : ℝ≥0) (M : Measure X) [IsFiniteMeasure M] :
      IsFiniteMeasure ((u : ℝ≥0∞) • M) := by
    constructor
    rw [Measure.smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.coe_lt_top (measure_lt_top _ _)
  have hDecomp (k : ℕ) : ∃ M : Measure X, IsFiniteMeasure M ∧
      F^[k] μ = M + (d : ℝ≥0∞)^k • G^[k] μ ∧ F^[k] ν = M + (d : ℝ≥0∞)^k • G^[k] ν := by
    induction k with
    | zero => exact ⟨0, inferInstance, by simp, by simp⟩
    | succ k ih =>
        obtain ⟨M, hM, hμ, hν⟩ := ih
        let : IsFiniteMeasure M := hM
        let : IsFiniteMeasure ((d : ℝ≥0∞) • (L ∘ₘ M)) := hScale d (L ∘ₘ M)
        let N := A + (d : ℝ≥0∞) • (L ∘ₘ M)
        have hstep (ζ : Measure X) [IsProbabilityMeasure ζ]
            (hζ : F^[k] ζ = M + (d : ℝ≥0∞)^k • G^[k] ζ) :
            F^[k + 1] ζ = N + (d : ℝ≥0∞)^(k + 1) • G^[k + 1] ζ := by
          let : IsProbabilityMeasure (F^[k] ζ) := isProbabilityMeasure_iterate_kernel_comp κ ζ k
          rw [Function.iterate_succ_apply']
          change κ ∘ₘ F^[k] ζ = _
          rw [hComp (F^[k] ζ), hζ, Measure.comp_add, Measure.comp_smul, smul_add, ← add_assoc,
            smul_smul, ← pow_succ', Function.iterate_succ_apply']
        exact ⟨N, inferInstance, hstep μ hμ, hstep ν hν⟩
  obtain ⟨M, hM, hμ, hν⟩ := hDecomp n
  let : IsProbabilityMeasure (G^[n] μ) := isProbabilityMeasure_iterate_kernel_comp L μ n
  let : IsProbabilityMeasure (G^[n] ν) := isProbabilityMeasure_iterate_kernel_comp L ν n
  let : IsFiniteMeasure M := hM
  have hFinite (ζ : Measure X) [IsProbabilityMeasure ζ] :
      IsFiniteMeasure ((d : ℝ≥0∞)^n • G^[n] ζ) := by
    let : IsProbabilityMeasure (G^[n] ζ) := isProbabilityMeasure_iterate_kernel_comp L ζ n
    simpa only [ENNReal.coe_pow] using hScale (d^n) (G^[n] ζ)
  let : IsFiniteMeasure ((d : ℝ≥0∞)^n • G^[n] μ) := hFinite μ
  let : IsFiniteMeasure ((d : ℝ≥0∞)^n • G^[n] ν) := hFinite ν
  have hprob (ζ : Measure X) [IsProbabilityMeasure ζ] : ζ.real B ≤ 1 := by
    rw [measureReal_def, ← ENNReal.toReal_one]
    exact ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one
  have hdiff : |(G^[n] μ).real B - (G^[n] ν).real B| ≤ 1 := abs_le.2
    ⟨by linarith [hprob (G^[n] ν), measureReal_nonneg (μ := G^[n] μ) (s := B)],
      by linarith [hprob (G^[n] μ), measureReal_nonneg (μ := G^[n] ν) (s := B)]⟩
  change |(F^[n] μ).real B - (F^[n] ν).real B| ≤ (d : ℝ)^n
  rw [hμ, hν, measureReal_add_apply, measureReal_add_apply]
  simp only [measureReal_ennreal_smul_apply, ENNReal.toReal_pow, ENNReal.coe_toReal]
  rw [show M.real B + (d : ℝ)^n * (G^[n] μ).real B -
      (M.real B + (d : ℝ)^n * (G^[n] ν).real B) =
      (d : ℝ)^n * ((G^[n] μ).real B - (G^[n] ν).real B) by ring,
    abs_mul, abs_of_nonneg (by positivity : 0 ≤ (d : ℝ)^n)]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hdiff (by positivity : 0 ≤ (d : ℝ)^n)

theorem invariant_probability_unique_of_uniform_minorization {X : Type*} [MeasurableSpace X]
    {κ : Kernel X X} [IsMarkovKernel κ] {η : Measure X} [IsProbabilityMeasure η]
    {c : ℝ≥0} (hc0 : 0 < c) (hc1 : c < 1) (hκ : ∀ x, (c : ℝ≥0∞) • η ≤ κ x)
    {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : κ ∘ₘ μ = μ) (hν : κ ∘ₘ ν = ν) : μ = ν := by
  ext B hB
  have hlt : (((1 - c : ℝ≥0) : ℝ)) < 1 := by
    exact_mod_cast tsub_lt_self (show (0 : ℝ≥0) < 1 from zero_lt_one) hc0
  have htend := tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity : 0 ≤ ((1 - c : ℝ≥0) : ℝ)) hlt
  let F (m : Measure X) := κ ∘ₘ m
  have hμ' : F μ = μ := hμ
  have hν' : F ν = ν := hν
  have hb (n : ℕ) : |μ.real B - ν.real B| ≤ ((1 - c : ℝ≥0) : ℝ) ^ n := by
    have h := event_discrepancy_iterate_le_of_uniform_minorization hc1 hκ μ ν n B
    change |(F^[n] μ).real B - (F^[n] ν).real B| ≤ _ at h
    rwa [Function.iterate_fixed hμ' n, Function.iterate_fixed hν' n] at h
  have h0 : |μ.real B - ν.real B| ≤ 0 :=
    le_of_tendsto_of_tendsto' tendsto_const_nhds htend hb
  have he : μ.real B = ν.real B := sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm h0 (abs_nonneg _)))
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp he

end Rhone.Probability
