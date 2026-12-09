/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Diffusion.WrightFisher.Selection.MutationConvergence
public import Rhone.Diffusion.WrightFisher.PathLawWeakClosure
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-! # Wright–Fisher path laws for arbitrary initial distributions -/

@[expose] public section

namespace Rhone.Diffusion

open MeasureTheory Set Filter Topology MarkovChain ProbabilityTheory Rhone.Probability
open scoped NNReal ENNReal BoundedContinuousFunction

private noncomputable def wfInitialGrid (N : ℕ) (x : ℝ) : Fin (N + 1) :=
  ⟨⌊clampUnit x * N⌋₊, Nat.lt_succ_of_le
    (Nat.floor_le_of_le (by
      nlinarith [(clampUnit_mem x).2, (Nat.cast_nonneg N : (0 : ℝ) ≤ N)]))⟩

private theorem measurable_wfInitialGrid (N : ℕ) : Measurable (wfInitialGrid N) := by
  let F (k : ℕ) : Fin (N + 1) := ⟨min k N, Nat.lt_succ_of_le (min_le_right _ _)⟩
  have heq : (fun x : ℝ => F ⌊clampUnit x * (N : ℝ)⌋₊) = wfInitialGrid N := by
    funext x
    apply Fin.ext
    exact min_eq_left (Nat.le_of_lt_succ (wfInitialGrid N x).isLt)
  rw [← heq]
  exact (measurable_of_countable F).comp
    (Nat.measurable_floor.comp (continuous_clampUnit.mul continuous_const).measurable)

private theorem wfInitialGrid_tendsto (x : ℝ) :
    Tendsto (fun N : ℕ => ((wfInitialGrid N x : ℕ) : ℝ) / N) atTop (𝓝 (clampUnit x)) := by
  let y := clampUnit x
  have hy : 0 ≤ y := (clampUnit_mem x).1
  have hb : Tendsto (fun N : ℕ => y - 1 / (N : ℝ)) atTop (𝓝 y) := by
    simpa using (tendsto_const_nhds (x := y)).sub tendsto_one_div_atTop_nhds_zero_nat
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hb tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with N hN
    have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
    have h1 : y * N - 1 < ⌊y * N⌋₊ := by linarith [Nat.lt_floor_add_one (y * N)]
    have he : y - 1 / (N : ℝ) = (y * N - 1) / N := by field_simp
    rw [he]
    exact div_le_div_of_nonneg_right h1.le hNpos.le
  · filter_upwards [eventually_ge_atTop 1] with N hN
    have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
    rw [div_le_iff₀ hNpos]
    exact Nat.floor_le (mul_nonneg hy (Nat.cast_nonneg N))

private theorem measurable_measure_eval_of_continuous_test
    {Ω : Type*} [MeasurableSpace Ω] [TopologicalSpace Ω] [BorelSpace Ω] [HasOuterApproxClosed Ω]
    {κ : ℝ → Measure Ω} (hκ : ∀ x, IsProbabilityMeasure (κ x))
    (hTests : ∀ f : Ω →ᵇ ℝ≥0, Measurable (fun x => ∫⁻ w, (f w : ℝ≥0∞) ∂κ x)) :
    Measurable κ := by
  apply Measure.measurable_of_measurable_coe
  intro s hs
  induction s, hs using MeasurableSet.induction_on_open with
  | isOpen U hU =>
    have hC : Measurable (fun x => κ x Uᶜ) := by
      refine ENNReal.measurable_of_tendsto (fun n => hTests (hU.isClosed_compl.apprSeq n)) ?_
      rw [tendsto_pi_nhds]
      exact fun x => HasOuterApproxClosed.tendsto_lintegral_apprSeq hU.isClosed_compl (κ x)
    have hE (x : ℝ) : κ x U = 1 - κ x Uᶜ := by
      let : IsProbabilityMeasure (κ x) := hκ x
      have h := measure_compl (μ := κ x) hU.measurableSet.compl (measure_ne_top _ _)
      simpa only [compl_compl, measure_univ] using h
    simp only [hE]
    exact measurable_const.sub hC
  | compl s hs ih =>
    have hE (x : ℝ) : κ x sᶜ = 1 - κ x s := by
      let : IsProbabilityMeasure (κ x) := hκ x
      rw [measure_compl hs (by finiteness), measure_univ]
    simp only [hE]
    exact measurable_const.sub ih
  | iUnion S hDisj hS ih =>
    simpa only [measure_iUnion hDisj hS] using Measurable.tsum ih

theorem wrightFisherSelectionMutation_pathKernel_exists
    (sigma : ℝ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∃ (κ : Kernel ℝ C(ℝ≥0, ℝ)), IsMarkovKernel κ ∧
      ∀ x : ℝ, IsWrightFisherSelectionMutationDiffusionLaw sigma a b (clampUnit x) (κ x) := by
  choose Q hQ using fun x : ℝ =>
    wrightFisherSelectionMutationDiffusionLaw_exists sigma ha hb (clampUnit_mem x)
  have hProb (x : ℝ) : IsProbabilityMeasure (Q x) := (hQ x).isProbabilityMeasure
  let P (x : ℝ) : ProbabilityMeasure C(ℝ≥0, ℝ) := ⟨Q x, hProb x⟩
  let A (N : ℕ) (i : Fin (N + 1)) : ProbabilityMeasure C(ℝ≥0, ℝ) :=
    chainPathLaw (wfSMChain sigma a b N) (fun z => ((z : ℕ) : ℝ) / N) (N : ℝ) i
  have hConv (x : ℝ) : Tendsto (fun N => A N (wfInitialGrid N x)) atTop (𝓝 (P x)) := by
    apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
    intro F
    have h := wfSMChain_pathLaw_tendsto_wrightFisherDiffusion sigma ha hb
      (fun N => wfInitialGrid N x) (wfInitialGrid_tendsto x) (hQ x) F
    refine h.congr fun N => ?_
    rw [integral_chainPathLaw _ _ _ _ F.continuous]
  have hMeas : Measurable Q := by
    apply measurable_measure_eval_of_continuous_test hProb
    intro f
    refine ENNReal.measurable_of_tendsto (f := fun N x =>
      ∫⁻ w, (f w : ℝ≥0∞) ∂(A N (wfInitialGrid N x) : Measure C(ℝ≥0, ℝ)))
      (fun N => (measurable_of_finite (fun i => ∫⁻ w, (f w : ℝ≥0∞)
        ∂(A N i : Measure C(ℝ≥0, ℝ)))).comp (measurable_wfInitialGrid N)) ?_
    rw [tendsto_pi_nhds]
    exact fun x => (ProbabilityMeasure.tendsto_iff_forall_lintegral_tendsto.mp (hConv x)) f
  exact ⟨⟨Q, hMeas⟩, ⟨hProb⟩, hQ⟩

theorem IsWrightFisherSelectionMutationDiffusionLaw.toInitialLaw
    {sigma a b x : ℝ} {P : Measure C(ℝ≥0, ℝ)}
    (hP : IsWrightFisherSelectionMutationDiffusionLaw sigma a b x P) :
    IsWrightFisherSelectionMutationInitialLaw sigma a b (Measure.dirac x) P := by
  let : IsProbabilityMeasure P := hP.isProbabilityMeasure
  refine ⟨inferInstance, ?_, hP.mem, hP.martingale⟩
  rw [Measure.map_congr hP.start, Measure.map_const, measure_univ, one_smul]

theorem IsWrightFisherSelectionMutationInitialLaw.of_pathKernel
    {sigma a b : ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (κ : Kernel ℝ C(ℝ≥0, ℝ)) [IsMarkovKernel κ]
    (hκ : ∀ᵐ x ∂μ, IsWrightFisherSelectionMutationDiffusionLaw sigma a b x (κ x)) :
    IsWrightFisherSelectionMutationInitialLaw sigma a b μ (κ ∘ₘ μ) := by
  let Ω := C(ℝ≥0, ℝ)
  let P := κ ∘ₘ μ
  let E (w : Ω) := w 0
  have hE : Measurable E := ContinuousMap.measurable_eval _
  have hStart : P.map E = μ := by
    ext s hs
    rw [Measure.map_comp μ κ hE, Measure.bind_apply hs (Kernel.aemeasurable _)]
    have he : (fun x => (κ.map E) x s) =ᵐ[μ] s.indicator (fun _ => 1) := by
      filter_upwards [hκ] with x hx
      rw [Kernel.map_apply' _ hE _ hs, ← Measure.map_apply hE hs]
      change (κ x).map (fun w => w 0) s = _
      rw [hx.toInitialLaw.2.1, Measure.dirac_apply' _ hs]
      rfl
    rw [lintegral_congr_ae he, lintegral_indicator_const hs, one_mul]
  have hClosed : IsClosed {w : Ω | ∀ t, w t ∈ Icc (0 : ℝ) 1} := by
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun u => isClosed_Icc.preimage (continuous_eval_const u)
  have hSupp : ∀ᵐ w ∂P, ∀ t, w t ∈ Icc (0 : ℝ) 1 :=
    Measure.ae_comp_of_ae_ae hClosed.measurableSet (hκ.mono fun _ hx => hx.mem)
  refine ⟨inferInstance, hStart, hSupp, ?_⟩
  rintro f ⟨p, rfl⟩ s t hst k r hr H
  let G := wfSelectionMutationGenerator sigma a b (fun z : ℝ => p.eval z)
  let J (w : Ω) := ∫ u in (s : ℝ)..t, G (w u.toNNReal)
  let D (w : Ω) := (p.eval (w t) - p.eval (w s) - J w) * H (fun j => w (r j))
  have hG : Continuous G := by
    have hp : G = fun z => z * (1 - z) / 2 * p.derivative.derivative.eval z +
        (sigma * z * (1 - z) + (a * (1 - z) - b * z) / 2) * p.derivative.eval z :=
      funext fun z => by
        unfold G wfSelectionMutationGenerator
        rw [wfGenerator_eval, Polynomial.deriv]
    rw [hp]
    fun_prop
  have hJ : Continuous J := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun (w : Ω) (u : ℝ) => G (w u.toNNReal))
    (hG.comp (continuous_eval.comp
      (continuous_fst.prodMk (continuous_real_toNNReal.comp continuous_snd)))) _ _
  have hD : Continuous D :=
    (((p.continuous.comp (continuous_eval_const t)).sub
      (p.continuous.comp (continuous_eval_const s))).sub hJ).mul
      (H.continuous.comp (continuous_pi fun j => continuous_eval_const (r j)))
  obtain ⟨A, hA⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (p.continuous.continuousOn (s := Icc (0 : ℝ) 1))
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hG.continuousOn (s := Icc (0 : ℝ) 1))
  have hDint : Integrable D P := by
    apply Integrable.of_bound hD.aestronglyMeasurable ((A + A + B * |(t : ℝ) - s|) * ‖H‖)
    filter_upwards [hSupp] with w hw
    have hJw : ‖J w‖ ≤ B * |(t : ℝ) - s| :=
      intervalIntegral.norm_integral_le_of_norm_le_const fun u _ => hB _ (hw _)
    have hwD : ‖p.eval (w t) - p.eval (w s) - J w‖ ≤ A + A + B * |(t : ℝ) - s| :=
      (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
        (add_le_add (hA _ (hw t)) (hA _ (hw s)))) hJw)
    dsimp only [D]
    rw [norm_mul]
    exact mul_le_mul hwD (H.norm_coe_le_norm _) (norm_nonneg _) ((norm_nonneg _).trans hwD)
  change (∫ w, D w ∂P) = 0
  have hComp : (∫ w, D w ∂P) = ∫ x, ∫ w, D w ∂κ x ∂μ := by
    dsimp only [P] at hDint ⊢
    rw [Measure.comp_eq_comp_const_apply] at hDint ⊢
    simpa only [Kernel.const_apply] using Kernel.integral_comp hDint
  rw [hComp]
  calc
    _ = ∫ _ : ℝ, (0 : ℝ) ∂μ := by
      apply integral_congr_ae
      filter_upwards [hκ] with x hx
      exact hx.martingale _ ⟨p, rfl⟩ s t hst k r hr H
    _ = 0 := integral_zero _ _

theorem wrightFisherSelectionMutationInitialLaw_existsUnique
    (sigma : ℝ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] (hμ : ∀ᵐ x ∂μ, x ∈ Icc (0 : ℝ) 1) :
    ∃! P : Measure C(ℝ≥0, ℝ), IsWrightFisherSelectionMutationInitialLaw sigma a b μ P := by
  obtain ⟨κ, hMarkov, hκ⟩ := wrightFisherSelectionMutation_pathKernel_exists sigma ha hb
  let : IsMarkovKernel κ := hMarkov
  have hLaw : IsWrightFisherSelectionMutationInitialLaw sigma a b μ (κ ∘ₘ μ) := by
    apply IsWrightFisherSelectionMutationInitialLaw.of_pathKernel κ
    filter_upwards [hμ] with x hx
    simpa only [clampUnit_of_mem hx] using hκ x
  exact ⟨_, hLaw, fun _ h => h.unique ha hb hLaw⟩

end Rhone.Diffusion
