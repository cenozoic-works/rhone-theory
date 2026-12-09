/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Diffusion.WrightFisher.StoppedPathDynkin
public import Mathlib.Data.Nat.Choose.Sum

/-! # Uniform increment moments of Wright–Fisher martingale laws -/

@[expose] public section

namespace Rhone.Diffusion

open MeasureTheory Set Filter Rhone.Probability
open scoped NNReal

private noncomputable def centeredCoeff (n i : ℕ) (y : ℝ) : ℝ :=
  (-1) ^ (i + n) * y ^ (n - i) * n.choose i

private noncomputable def wfDrift (sigma a b x : ℝ) : ℝ :=
  sigma * x * (1 - x) + (a * (1 - x) - b * x) / 2

private theorem generator_pow (sigma a b x : ℝ) (i : ℕ) :
    wfSelectionMutationGenerator sigma a b (fun y => y ^ i) x =
      x * (1 - x) / 2 * ((i : ℝ) * (↑(i - 1) * x ^ ((i - 1) - 1))) +
        wfDrift sigma a b x * ((i : ℝ) * x ^ (i - 1)) := by
  have hD : deriv (fun y : ℝ => y ^ i) = fun y => (i : ℝ) * y ^ (i - 1) :=
    funext fun y => deriv_pow_field (𝕜 := ℝ) (x := y) i
  simp only [wfSelectionMutationGenerator, wfGenerator, wfDrift, hD, deriv_const_mul_field,
    deriv_pow_field]

private theorem abs_drift_le (sigma a b : ℝ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    |wfDrift sigma a b x| ≤ |sigma| + (|a| + |b|) / 2 := by
  have h₁ : 0 ≤ 1 - x := sub_nonneg.mpr hx.2
  have h₂ : 1 - x ≤ 1 := by linarith [hx.1]
  unfold wfDrift
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul, abs_mul, abs_of_nonneg hx.1, abs_of_nonneg h₁]
    exact (mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) hx.1) h₂).trans
      (mul_le_of_le_one_right (abs_nonneg _) hx.2)
  · rw [abs_div, abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))]
    apply div_le_div_of_nonneg_right _ (by norm_num)
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg h₁, abs_of_nonneg hx.1]
    exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) h₂)
      (mul_le_of_le_one_right (abs_nonneg _) hx.2)

private noncomputable def centeredGenerator (sigma a b : ℝ) (n : ℕ) (y x : ℝ) : ℝ :=
  ∑ i ∈ Finset.range (n + 1), centeredCoeff n i y *
    wfSelectionMutationGenerator sigma a b (fun z => z ^ i) x

private theorem centeredGenerator_two (sigma a b y x : ℝ) :
    centeredGenerator sigma a b 2 y x =
      x * (1 - x) + 2 * wfDrift sigma a b x * (x - y) := by
  norm_num [centeredGenerator, centeredCoeff, generator_pow, Finset.sum_range_succ, Nat.choose]
  ring

private theorem centeredGenerator_four (sigma a b y x : ℝ) :
    centeredGenerator sigma a b 4 y x =
      6 * x * (1 - x) * (x - y)^2 + 4 * wfDrift sigma a b x * (x - y)^3 := by
  norm_num [centeredGenerator, centeredCoeff, generator_pow, Finset.sum_range_succ, Nat.choose]
  ring

private theorem centered_pow_dynkin {sigma a b : ℝ} {μ : Measure ℝ}
    {P : Measure C(ℝ≥0, ℝ)} (hP : IsWrightFisherSelectionMutationInitialLaw sigma a b μ P)
    (n : ℕ) (hn : 0 < n) (s t : ℝ≥0) (hst : s ≤ t) :
    (∫ w, (w t - w s) ^ n ∂P) = ∫ u in (s : ℝ)..t,
      ∫ w, centeredGenerator sigma a b n (w s) (w u.toNNReal) ∂P := by
  let : IsProbabilityMeasure P := hP.1
  let Ω := C(ℝ≥0, ℝ)
  let X (u : ℝ≥0) (w : Ω) := clampUnit (w u)
  let G (i : ℕ) := wfSelectionMutationGenerator sigma a b (fun z => z ^ i)
  let E (i : ℕ) (w : Ω) := centeredCoeff n i (X s w) * ((X t w)^i - (X s w)^i)
  let L (i : ℕ) (u : ℝ) (w : Ω) := centeredCoeff n i (X s w) * G i (X u.toNNReal w)
  have hX (u : ℝ≥0) : Continuous (X u) := continuous_clampUnit.comp (continuous_eval_const u)
  have hXj : Continuous (fun uw : ℝ × Ω => X uw.1.toNNReal uw.2) :=
    continuous_clampUnit.comp (continuous_eval.comp
      (continuous_snd.prodMk (continuous_real_toNNReal.comp continuous_fst)))
  have hc (i : ℕ) : Continuous (centeredCoeff n i) := by unfold centeredCoeff; fun_prop
  have hG (i : ℕ) : Continuous (G i) := by
    change Continuous (fun x => wfSelectionMutationGenerator sigma a b (fun z => z ^ i) x)
    simp only [generator_pow, wfDrift]
    fun_prop
  have hL (i : ℕ) : Continuous (Function.uncurry (L i)) :=
    ((hc i).comp ((hX s).comp continuous_snd)).mul ((hG i).comp hXj)
  have hCompact (i : ℕ) : ∃ B : ℝ, ∀ y ∈ Icc (0 : ℝ) 1, ∀ x ∈ Icc (0 : ℝ) 1,
      ‖centeredCoeff n i y * G i x‖ ≤ B := by
    let f (z : ℝ × ℝ) := centeredCoeff n i z.1 * G i z.2
    have hF : Continuous f := ((hc i).comp continuous_fst).mul ((hG i).comp continuous_snd)
    obtain ⟨B, hB⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
      hF.continuousOn
    exact ⟨B, fun y hy x hx => hB (y, x) ⟨hy, hx⟩⟩
  let R := volume.restrict (uIoc (s : ℝ) (t : ℝ))
  let : IsFiniteMeasure R := by
    dsimp only [R]
    rw [uIoc_of_le (show (s : ℝ) ≤ t from hst)]
    infer_instance
  have hLi (i : ℕ) : Integrable (Function.uncurry (L i)) (R.prod P) := by
    obtain ⟨B, hB⟩ := hCompact i
    exact Integrable.of_bound (hL i).aestronglyMeasurable B
      (ae_of_all _ fun uw => hB _ (clampUnit_mem _) _ (clampUnit_mem _))
  have hEi (i : ℕ) : Integrable (E i) P := by
    let f (z : ℝ × ℝ) := centeredCoeff n i z.1 * (z.2 ^ i - z.1 ^ i)
    have hF : Continuous f := ((hc i).comp continuous_fst).mul
      ((continuous_snd.pow i).sub (continuous_fst.pow i))
    obtain ⟨B, hB⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
      hF.continuousOn
    exact Integrable.of_bound (hF.comp ((hX s).prodMk (hX t))).aestronglyMeasurable B
      (ae_of_all _ fun w => hB (X s w, X t w) ⟨clampUnit_mem _, clampUnit_mem _⟩)
  have hRel (i : ℕ) : (∫ w, E i w ∂P) = ∫ u in (s : ℝ)..t, ∫ w, L i u w ∂P := by
    let H (w : Ω) := centeredCoeff n i (X s w)
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
      ((hc i).continuousOn (s := Icc (0 : ℝ) 1))
    have hMp := hP.integral_dynkin_mul_stopped_path (contDiff_id.pow i) s t hst H
      ((hc i).comp (hX s)).measurable C (fun w => by
        simpa only [Real.norm_eq_abs] using hC (X s w) (clampUnit_mem _))
    have hInt : Integrable (fun w => ∫ u in (s : ℝ)..t, L i u w) P := by
      simpa only [intervalIntegral.integral_of_le (show (s : ℝ) ≤ t from hst), R,
        uIoc_of_le (show (s : ℝ) ≤ t from hst), Function.uncurry] using (hLi i).integral_prod_right
    rw [intervalIntegral_integral_swap (hLi i)]
    apply sub_eq_zero.mp
    rw [← integral_sub (hEi i) hInt]
    refine (integral_congr_ae ?_).trans hMp
    filter_upwards [hP.2.2.1] with w hw
    have hx (u : ℝ≥0) : X u w = w u := clampUnit_of_mem (hw u)
    have hStop : X s (stopContinuousPath s w) = w s := by
      change clampUnit (w (min s s)) = w s
      rw [min_self, clampUnit_of_mem (hw s)]
    simp only [E, L, H, hx, hStop, G, id_eq, intervalIntegral.integral_const_mul]
    ring
  have hExpand (y x : ℝ) : (x - y) ^ n =
      ∑ i ∈ Finset.range (n + 1), centeredCoeff n i y * x ^ i := by
    rw [sub_pow]
    apply Finset.sum_congr rfl
    intro i _
    unfold centeredCoeff
    ring
  calc
    _ = ∫ w, ∑ i ∈ Finset.range (n + 1), E i w ∂P := by
      apply integral_congr_ae
      filter_upwards [hP.2.2.1] with w hw
      have hx (u : ℝ≥0) : X u w = w u := clampUnit_of_mem (hw u)
      simp only [E, hx, mul_sub, Finset.sum_sub_distrib, ← hExpand, sub_self,
        zero_pow hn.ne', sub_zero]
    _ = ∫ u in (s : ℝ)..t, ∫ w, ∑ i ∈ Finset.range (n + 1), L i u w ∂P := by
      rw [integral_finsetSum _ (fun i _ => hEi i)]
      calc
        _ = ∑ i ∈ Finset.range (n + 1), (∫ u in (s : ℝ)..t, ∫ w, L i u w ∂P) :=
          Finset.sum_congr rfl (fun i _ => hRel i)
        _ = _ := by
          rw [← intervalIntegral.integral_finsetSum]
          · apply intervalIntegral.integral_congr
            intro u _
            have hI (i : ℕ) : Integrable (L i u) P := by
              obtain ⟨B, hB⟩ := hCompact i
              exact Integrable.of_bound
                ((hL i).comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
                B (ae_of_all _ fun w => hB _ (clampUnit_mem _) _ (clampUnit_mem _))
            exact (integral_finsetSum _ (fun i _ => hI i)).symm
          · intro i _
            simpa only [intervalIntegrable_iff, IntegrableOn, R, Function.uncurry] using
              (hLi i).integral_prod_left
    _ = _ := by
      apply intervalIntegral.integral_congr
      intro u _
      apply integral_congr_ae
      filter_upwards [hP.2.2.1] with w hw
      have hx (v : ℝ≥0) : X v w = w v := clampUnit_of_mem (hw v)
      simp only [centeredGenerator, L, G, hx]

private theorem integrable_joint_eval {Ω : Type*} [MeasurableSpace Ω] [TopologicalSpace Ω]
    [BorelSpace Ω] {P : Measure Ω} [IsFiniteMeasure P] {X Y : Ω → ℝ}
    (hX : Continuous X) (hY : Continuous Y)
    (hsupp : ∀ᵐ w ∂P, (X w, Y w) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)
    {g : ℝ × ℝ → ℝ} (hg : Continuous g) : Integrable (fun w => g (X w, Y w)) P := by
  obtain ⟨B, hB⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    hg.continuousOn
  exact Integrable.of_bound (hg.comp (hX.prodMk hY)).aestronglyMeasurable B
    (hsupp.mono fun w hw => hB (X w, Y w) hw)

private theorem continuous_expectation_joint_eval
    {P : Measure C(ℝ≥0, ℝ)} [IsFiniteMeasure P]
    (hsupp : ∀ᵐ w ∂P, ∀ t, w t ∈ Icc (0 : ℝ) 1) (s : ℝ≥0)
    {g : ℝ × ℝ → ℝ} (hg : Continuous g) :
    Continuous (fun u : ℝ => ∫ w, g (w s, w u.toNNReal) ∂P) := by
  obtain ⟨B, hB⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    hg.continuousOn
  exact continuous_of_dominated
    (fun u => (hg.comp ((continuous_eval_const s).prodMk
      (continuous_eval_const u.toNNReal))).aestronglyMeasurable)
    (fun u => hsupp.mono fun w hw => hB (w s, w u.toNNReal) ⟨hw _, hw _⟩)
    (integrable_const B)
    (ae_of_all _ fun w => hg.comp (continuous_const.prodMk
      (w.continuous.comp continuous_real_toNNReal)))

private theorem continuous_centeredGenerator (sigma a b : ℝ) (n : ℕ) :
    Continuous (fun z : ℝ × ℝ => centeredGenerator sigma a b n z.1 z.2) := by
  unfold centeredGenerator
  simp only [generator_pow, wfDrift, centeredCoeff]
  fun_prop

private theorem centeredGenerator_two_le (sigma a b : ℝ) {y x : ℝ}
    (hy : y ∈ Icc (0 : ℝ) 1) (hx : x ∈ Icc (0 : ℝ) 1) :
    centeredGenerator sigma a b 2 y x ≤ 1 + 2 * (|sigma| + (|a| + |b|) / 2) := by
  have hxy : |x - y| ≤ 1 := abs_le.2
    ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩
  have hxx : x * (1 - x) ≤ 1 := by nlinarith [sq_nonneg x, hx.2]
  have hD : wfDrift sigma a b x * (x - y) ≤ |sigma| + (|a| + |b|) / 2 := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) hxy).trans (abs_drift_le sigma a b hx)
  rw [centeredGenerator_two]
  linarith

private theorem centeredGenerator_four_le (sigma a b : ℝ) {y x : ℝ}
    (hy : y ∈ Icc (0 : ℝ) 1) (hx : x ∈ Icc (0 : ℝ) 1) :
    centeredGenerator sigma a b 4 y x ≤ (6 + 4 * (|sigma| + (|a| + |b|) / 2)) * (x - y)^2 := by
  have hxy : |x - y| ≤ 1 := abs_le.2
    ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩
  have hxx : x * (1 - x) ≤ 1 := by nlinarith [sq_nonneg x, hx.2]
  have hD : wfDrift sigma a b x * (x - y) ≤ |sigma| + (|a| + |b|) / 2 := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) hxy).trans (abs_drift_le sigma a b hx)
  have h := mul_le_mul_of_nonneg_right (show 6 * (x * (1 - x)) +
      4 * (wfDrift sigma a b x * (x - y)) ≤ 6 + 4 * (|sigma| + (|a| + |b|) / 2) by
        linarith) (sq_nonneg (x - y))
  rw [centeredGenerator_four]
  convert h using 1
  ring

theorem IsWrightFisherSelectionMutationInitialLaw.integral_square_increment_le
    {sigma a b : ℝ} {μ : Measure ℝ} {P : Measure C(ℝ≥0, ℝ)}
    (hP : IsWrightFisherSelectionMutationInitialLaw sigma a b μ P)
    (s t : ℝ≥0) (hst : s ≤ t) :
    (∫ w, (w t - w s) ^ 2 ∂P) ≤ (1 + 2 * (|sigma| + (|a| + |b|) / 2)) * ((t : ℝ) - s) := by
  let : IsProbabilityMeasure P := hP.1
  let c := 1 + 2 * (|sigma| + (|a| + |b|) / 2)
  let G (z : ℝ × ℝ) := centeredGenerator sigma a b 2 z.1 z.2
  have hG : Continuous G := continuous_centeredGenerator sigma a b 2
  have hsupp := hP.2.2.1
  rw [centered_pow_dynkin hP 2 (by decide) s t hst]
  calc
    _ ≤ ∫ _ in (s : ℝ)..t, c := by
      apply intervalIntegral.integral_mono_on (show (s : ℝ) ≤ t from hst)
        ((continuous_expectation_joint_eval hsupp s hG).intervalIntegrable _ _)
        (continuous_const.intervalIntegrable _ _)
      intro u _
      have hInt := integrable_joint_eval (continuous_eval_const s)
        (continuous_eval_const u.toNNReal) (hsupp.mono fun w hw => ⟨hw s, hw _⟩) hG
      simpa only [integral_const, probReal_univ, one_smul] using
        integral_mono_ae hInt (integrable_const c)
          (hsupp.mono fun w hw => centeredGenerator_two_le sigma a b (hw s) (hw _))
    _ = _ := by rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]

theorem IsWrightFisherSelectionMutationInitialLaw.integral_fourth_increment_le
    {sigma a b : ℝ} {μ : Measure ℝ} {P : Measure C(ℝ≥0, ℝ)}
    (hP : IsWrightFisherSelectionMutationInitialLaw sigma a b μ P) (s t : ℝ≥0) :
    let k := |sigma| + (|a| + |b|) / 2
    (∫ w, dist (w t) (w s) ^ 4 ∂P) ≤ (6 + 4 * k) * (1 + 2 * k) * dist t s ^ 2 := by
  let : IsProbabilityMeasure P := hP.1
  intro k
  wlog hst : s ≤ t generalizing s t
  · simpa only [dist_comm] using this t s (le_of_not_ge hst)
  have hsupp := hP.2.2.1
  let G (z : ℝ × ℝ) := centeredGenerator sigma a b 4 z.1 z.2
  let J (z : ℝ × ℝ) := (6 + 4 * k) * (z.2 - z.1)^2
  have hG : Continuous G := continuous_centeredGenerator sigma a b 4
  have hJ : Continuous J := by unfold J; fun_prop
  have hk : 0 ≤ k := by unfold k; positivity
  have hC : 0 ≤ 6 + 4 * k := by positivity
  have h1 : 0 ≤ 1 + 2 * k := by positivity
  rw [show (fun w : C(ℝ≥0, ℝ) => dist (w t) (w s) ^ 4) =
      (fun w => (w t - w s)^4) by funext; rw [Real.dist_eq, ← abs_pow, abs_of_nonneg]; positivity,
    centered_pow_dynkin hP 4 (by decide) s t hst, NNReal.dist_eq,
    abs_of_nonneg (sub_nonneg.mpr (show (s : ℝ) ≤ t from hst))]
  calc
    _ ≤ ∫ u in (s : ℝ)..t, ∫ w, J (w s, w u.toNNReal) ∂P := by
      apply intervalIntegral.integral_mono_on (show (s : ℝ) ≤ t from hst)
        ((continuous_expectation_joint_eval hsupp s hG).intervalIntegrable _ _)
        ((continuous_expectation_joint_eval hsupp s hJ).intervalIntegrable _ _)
      intro u _
      have hI {f : ℝ × ℝ → ℝ} (hf : Continuous f) := integrable_joint_eval
        (continuous_eval_const s) (continuous_eval_const u.toNNReal)
        (hsupp.mono fun w hw => ⟨hw s, hw _⟩) hf
      exact integral_mono_ae (hI hG) (hI hJ)
        (hsupp.mono fun w hw => centeredGenerator_four_le sigma a b (hw s) (hw _))
    _ ≤ ∫ _ in (s : ℝ)..t, (6 + 4 * k) * ((1 + 2 * k) * ((t : ℝ) - s)) := by
      apply intervalIntegral.integral_mono_on (show (s : ℝ) ≤ t from hst)
        ((continuous_expectation_joint_eval hsupp s hJ).intervalIntegrable _ _)
        (continuous_const.intervalIntegrable _ _)
      intro u hu
      have hu0 : 0 ≤ u := s.coe_nonneg.trans hu.1
      have hsu : s ≤ u.toNNReal := by
        rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hu0]
        exact hu.1
      simp only [J, integral_const_mul]
      apply mul_le_mul_of_nonneg_left _ hC
      refine (hP.integral_square_increment_le s u.toNNReal hsu).trans ?_
      rw [Real.coe_toNNReal _ hu0]
      exact mul_le_mul_of_nonneg_left (sub_le_sub_right hu.2 _) h1
    _ = _ := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring

end Rhone.Diffusion
