/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.TwoLocusProcess
public import Rhone.Diffusion.TwoLocus.PathLawKernel
public import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-! # Data processing for the two-locus diffusion -/

@[expose] public section

namespace Rhone.Coalescent

open MeasureTheory ProbabilityTheory InformationTheory Set MvPolynomial Diffusion Analysis
open scoped NNReal ENNReal BoundedContinuousFunction

variable {KA KB : ℕ}

noncomputable def twoLocusMarginal (P : Measure C(ℝ≥0, Fin KA × Fin KB → ℝ))
    (t : ℝ≥0) : Measure (gameteSimplex KA KB) :=
  (P.map (fun w => w t)).comap Subtype.val

private theorem simplexMeasurableEmbedding :
    MeasurableEmbedding (Subtype.val : gameteSimplex KA KB → Fin KA × Fin KB → ℝ) :=
  MeasurableEmbedding.subtype_coe isCompact_gameteSimplex.isClosed.measurableSet

private theorem twoLocusMarginal_map {P : Measure C(ℝ≥0, Fin KA × Fin KB → ℝ)}
    (hP : ∀ᵐ w ∂P, ∀ t, w t ∈ gameteSimplex KA KB) (t : ℝ≥0) :
    (twoLocusMarginal P t).map Subtype.val = P.map (fun w => w t) := by
  rw [twoLocusMarginal, simplexMeasurableEmbedding.map_comap, Subtype.range_coe]
  refine Measure.restrict_eq_self_of_ae_mem ?_
  exact (ae_map_iff (ContinuousMap.measurable_eval t).aemeasurable
    isCompact_gameteSimplex.isClosed.measurableSet).2 (hP.mono fun w hw => hw t)

private theorem twoLocusMarginal_isProbability
    {P : Measure C(ℝ≥0, Fin KA × Fin KB → ℝ)} [IsProbabilityMeasure P]
    (hP : ∀ᵐ w ∂P, ∀ t, w t ∈ gameteSimplex KA KB) (t : ℝ≥0) :
    IsProbabilityMeasure (twoLocusMarginal P t) := by
  apply (Measure.isProbabilityMeasure_map_iff measurable_subtype_coe.aemeasurable).1
  rw [twoLocusMarginal_map hP t]
  exact (Measure.isProbabilityMeasure_map_iff
    (ContinuousMap.measurable_eval t).aemeasurable).2 inferInstance

theorem IsTwoLocusProcessLaw.unique
    {θA θB ρ : ℝ} {πA : Fin KA → ℝ} {πB : Fin KB → ℝ} {i₀ : Fin KA} {σ : ℝ}
    {ν : Measure (gameteSimplex KA KB)} {P Q : Measure C(ℝ≥0, Fin KA × Fin KB → ℝ)}
    (hP : IsTwoLocusProcessLaw θA θB ρ πA πB i₀ σ ν P)
    (hQ : IsTwoLocusProcessLaw θA θB ρ πA πB i₀ σ ν Q) : P = Q := by
  apply simplexDiffusion_polynomialDrift_unique (twoLocusDrift θA θB ρ πA πB i₀ σ)
  · refine ⟨hP.isProbabilityMeasure, hP.mem, ?_⟩
    intro f s t hst k r hr h
    simpa only [twoLocusGenerator_eq_simplexDiffusionOp] using hP.martingale f s t hst k r hr h
  · refine ⟨hQ.isProbabilityMeasure, hQ.mem, ?_⟩
    intro f s t hst k r hr h
    simpa only [twoLocusGenerator_eq_simplexDiffusionOp] using hQ.martingale f s t hst k r hr h
  · exact hP.initial.trans hQ.initial.symm

def twoLocusShift (a : ℝ≥0) (w : C(ℝ≥0, Fin KA × Fin KB → ℝ)) :
    C(ℝ≥0, Fin KA × Fin KB → ℝ) :=
  w.comp ⟨fun u => a + u, continuous_const.add continuous_id⟩

private theorem continuous_twoLocusShift (a : ℝ≥0) :
    Continuous (twoLocusShift (KA := KA) (KB := KB) a) :=
  ContinuousMap.continuous_precomp _

theorem IsTwoLocusProcessLaw.shift
    {θA θB ρ : ℝ} {πA : Fin KA → ℝ} {πB : Fin KB → ℝ} {i₀ : Fin KA} {σ : ℝ}
    {ν : Measure (gameteSimplex KA KB)} {P : Measure C(ℝ≥0, Fin KA × Fin KB → ℝ)}
    (hP : IsTwoLocusProcessLaw θA θB ρ πA πB i₀ σ ν P) (a : ℝ≥0) :
    IsTwoLocusProcessLaw θA θB ρ πA πB i₀ σ (twoLocusMarginal P a)
      (P.map (twoLocusShift a)) := by
  let Ω := C(ℝ≥0, Fin KA × Fin KB → ℝ)
  let : IsProbabilityMeasure P := hP.isProbabilityMeasure
  have hs := (continuous_twoLocusShift (KA := KA) (KB := KB) a).measurable
  have hSet : MeasurableSet {w : Ω | ∀ t, w t ∈ gameteSimplex KA KB} := by
    rw [Set.ofPred_forall]
    exact (isClosed_iInter fun t => isCompact_gameteSimplex.isClosed.preimage
      (continuous_eval_const t)).measurableSet
  refine ⟨(Measure.isProbabilityMeasure_map_iff hs.aemeasurable).2 inferInstance, ?_, ?_, ?_⟩
  · rw [Measure.map_map (ContinuousMap.measurable_eval 0) hs, twoLocusMarginal_map hP.mem]
    have hE : (fun w : Ω => w 0) ∘ twoLocusShift a = fun w => w a := by
      funext w
      change w (a + 0) = w a
      rw [add_zero]
    rw [hE]
  · exact (ae_map_iff hs.aemeasurable hSet).2 (hP.mem.mono fun w hw t => hw (a + t))
  intro f s t hst k r hr h
  let G (x : Fin KA × Fin KB → ℝ) := eval x (twoLocusGenerator θA θB ρ πA πB i₀ σ f)
  let H (w : Ω) := (eval (w t) f - eval (w s) f -
    ∫ u in (s : ℝ)..t, G (w u.toNNReal)) * h (fun j => w (r j))
  have hG : Continuous G := MvPolynomial.continuous_eval _
  have hInt : Continuous (fun w : Ω => ∫ u in (s : ℝ)..t, G (w u.toNNReal)) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun (w : Ω) (u : ℝ) => G (w u.toNNReal))
      (hG.comp (continuous_eval.comp
        (continuous_fst.prodMk (continuous_real_toNNReal.comp continuous_snd)))) _ _
  have hH : Continuous H :=
    ((((MvPolynomial.continuous_eval f).comp (continuous_eval_const t)).sub
      ((MvPolynomial.continuous_eval f).comp (continuous_eval_const s))).sub hInt).mul
      (h.continuous.comp (continuous_pi fun j => continuous_eval_const (r j)))
  have hw (w : Ω) :
      (∫ u in (s : ℝ)..t, G (w (a + u.toNNReal))) =
        ∫ u in ((a + s : ℝ≥0) : ℝ)..(a + t : ℝ≥0), G (w u.toNNReal) := by
    calc
      _ = ∫ u in (s : ℝ)..t, G (w ((a : ℝ) + u).toNNReal) := by
        apply intervalIntegral.integral_congr
        intro u hu
        rw [uIcc_of_le (show (s : ℝ) ≤ t from hst)] at hu
        have hu0 : 0 ≤ u := s.coe_nonneg.trans hu.1
        have he : a + u.toNNReal = ((a : ℝ) + u).toNNReal := by
          apply NNReal.coe_injective
          rw [NNReal.coe_add, Real.coe_toNNReal _ hu0,
            Real.coe_toNNReal _ (add_nonneg a.coe_nonneg hu0)]
        change G (w (a + u.toNNReal)) = G (w ((a : ℝ) + u).toNNReal)
        rw [he]
      _ = _ := by
        simpa only [NNReal.coe_add] using
          intervalIntegral.integral_comp_add_left (fun u : ℝ => G (w u.toNNReal))
            (a := (s : ℝ)) (b := (t : ℝ)) (a : ℝ)
  change (∫ w, H w ∂P.map (twoLocusShift a)) = 0
  rw [integral_map hs.aemeasurable hH.aestronglyMeasurable]
  have hM := hP.martingale f (a + s) (a + t) (add_le_add le_rfl hst) k
    (fun j => a + r j) (fun j => add_le_add le_rfl (hr j)) h
  refine (integral_congr_ae ?_).trans hM
  filter_upwards [] with w
  change (eval (w (a + t)) f - eval (w (a + s)) f -
      ∫ u in (s : ℝ)..t, G (w (a + u.toNNReal))) * h (fun j => w (a + r j)) = _
  rw [hw]

theorem twoLocus_processPathKernel_exists
    {θA θB ρ : ℝ} (hθA : 0 ≤ θA) (hθB : 0 ≤ θB) (hρ : 0 ≤ ρ)
    {πA : Fin KA → ℝ} {πB : Fin KB → ℝ}
    (hπA0 : ∀ i, 0 ≤ πA i) (hπB0 : ∀ j, 0 ≤ πB j)
    (hπA : ∑ i, πA i = 1) (hπB : ∑ j, πB j = 1) (i₀ : Fin KA) (σ : ℝ) :
    ∃ κ : Kernel (gameteSimplex KA KB) C(ℝ≥0, Fin KA × Fin KB → ℝ),
      IsMarkovKernel κ ∧ ∀ x, IsTwoLocusProcessLaw θA θB ρ πA πB i₀ σ (Measure.dirac x) (κ x) := by
  obtain ⟨κ, hκ⟩ := twoLocus_fixedStart_pathLaw_kernel_exists hθA hθB hρ hπA0 hπB0 hπA hπB i₀ σ
  refine ⟨κ, ⟨fun x => (hκ x).1⟩, fun x => ?_⟩
  obtain ⟨hProb, hStart, hMem, hM⟩ := hκ x
  let : IsProbabilityMeasure (κ x) := hProb
  refine ⟨hProb, ?_, hMem, hM⟩
  rw [Measure.map_congr hStart, Measure.map_const, Measure.map_dirac' measurable_subtype_coe,
    measure_univ, one_smul]

theorem IsTwoLocusProcessLaw.of_pathKernel
    {θA θB ρ : ℝ} {πA : Fin KA → ℝ} {πB : Fin KB → ℝ} {i₀ : Fin KA} {σ : ℝ}
    {ν : Measure (gameteSimplex KA KB)} [IsProbabilityMeasure ν]
    (κ : Kernel (gameteSimplex KA KB) C(ℝ≥0, Fin KA × Fin KB → ℝ)) [IsMarkovKernel κ]
    (hκ : ∀ x, IsTwoLocusProcessLaw θA θB ρ πA πB i₀ σ (Measure.dirac x) (κ x)) :
    IsTwoLocusProcessLaw θA θB ρ πA πB i₀ σ ν (κ ∘ₘ ν) := by
  let Ω := C(ℝ≥0, Fin KA × Fin KB → ℝ)
  let P := κ ∘ₘ ν
  let : IsProbabilityMeasure P := inferInstance
  let E (w : Ω) := w 0
  have hE : Measurable E := ContinuousMap.measurable_eval 0
  have hStart : P.map E = ν.map Subtype.val := by
    ext s hs
    rw [Measure.map_comp ν κ hE, Measure.bind_apply hs (Kernel.aemeasurable _),
      Measure.map_apply measurable_subtype_coe hs]
    have he (x : gameteSimplex KA KB) : (κ.map E) x s = (Subtype.val ⁻¹' s).indicator
        (fun _ => (1 : ℝ≥0∞)) x := by
      rw [Kernel.map_apply' _ hE _ hs, ← Measure.map_apply hE hs]
      change ((κ x).map (fun w => w 0)) s = _
      rw [(hκ x).initial, Measure.map_apply measurable_subtype_coe hs,
        Measure.dirac_apply' _ (measurable_subtype_coe hs)]
      rfl
    simp only [he, lintegral_indicator_const (measurable_subtype_coe hs), one_mul]
  have hClosed : IsClosed {w : Ω | ∀ t, w t ∈ gameteSimplex KA KB} := by
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun u =>
      isCompact_gameteSimplex.isClosed.preimage (continuous_eval_const u)
  have hSupp : ∀ᵐ w ∂P, ∀ t, w t ∈ gameteSimplex KA KB :=
    Measure.ae_comp_of_ae_ae hClosed.measurableSet (ae_of_all _ fun x => (hκ x).mem)
  refine ⟨inferInstance, hStart, hSupp, ?_⟩
  intro f s t hst k r hr h
  let g := twoLocusGenerator θA θB ρ πA πB i₀ σ f
  let F := vecTestBCF (MvPolynomial.continuous_eval f) (MvPolynomial.continuous_eval g) s t r h
  have hEval {M : Measure Ω} (hM : ∀ᵐ w ∂M, ∀ t, w t ∈ gameteSimplex KA KB) :
      (∫ w, F w ∂M) = ∫ w, (eval (w t) f - eval (w s) f -
        ∫ u in (s : ℝ)..t, eval (w u.toNNReal) g) * h (fun j => w (r j)) ∂M := by
    apply integral_congr_ae
    filter_upwards [hM] with w hw
    have hc (v : ℝ≥0) : clampVec (w v) = w v :=
      clampVec_of_mem (gameteSimplex_subset_cube (hw v))
    simp only [F, vecTestBCF_apply, vecTest, hc]
  change (∫ w, (eval (w t) f - eval (w s) f -
    ∫ u in (s : ℝ)..t, eval (w u.toNNReal) g) * h (fun j => w (r j)) ∂P) = 0
  rw [← hEval hSupp]
  have hI : Integrable F P := BoundedContinuousFunction.integrable (μ := P) F
  have hComp : (∫ w, F w ∂P) = ∫ x, ∫ w, F w ∂κ x ∂ν := by
    dsimp only [P] at hI ⊢
    rw [Measure.comp_eq_comp_const_apply] at hI ⊢
    simpa only [Kernel.const_apply] using Kernel.integral_comp hI
  rw [hComp]
  have hzero (x : gameteSimplex KA KB) : (∫ w, F w ∂κ x) = 0 :=
    (hEval (hκ x).mem).trans ((hκ x).martingale f s t hst k r hr h)
  simp only [hzero, integral_zero]

noncomputable def twoLocusTransition (κ : Kernel (gameteSimplex KA KB)
    C(ℝ≥0, Fin KA × Fin KB → ℝ)) (t : ℝ≥0) : Kernel (gameteSimplex KA KB) (gameteSimplex KA KB) :=
  ⟨fun x => twoLocusMarginal (κ x) t, by
    apply Measure.measurable_of_measurable_coe
    intro B hB
    have himage := (simplexMeasurableEmbedding (KA := KA) (KB := KB)).measurableSet_image' hB
    simp only [twoLocusMarginal, simplexMeasurableEmbedding.comap_apply,
      Measure.map_apply (ContinuousMap.measurable_eval t) himage]
    exact κ.measurable_coe ((ContinuousMap.measurable_eval t) himage)⟩

theorem isMarkovKernel_twoLocusTransition
    {κ : Kernel (gameteSimplex KA KB) C(ℝ≥0, Fin KA × Fin KB → ℝ)} [IsMarkovKernel κ]
    (hκ : ∀ x, ∀ᵐ w ∂κ x, ∀ t, w t ∈ gameteSimplex KA KB) (t : ℝ≥0) :
    IsMarkovKernel (twoLocusTransition κ t) :=
  ⟨fun x => twoLocusMarginal_isProbability (hκ x) t⟩

private theorem twoLocusTransition_comp_eq_marginal
    {κ : Kernel (gameteSimplex KA KB) C(ℝ≥0, Fin KA × Fin KB → ℝ)} [IsMarkovKernel κ]
    (hκ : ∀ x, ∀ᵐ w ∂κ x, ∀ t, w t ∈ gameteSimplex KA KB)
    (ν : Measure (gameteSimplex KA KB)) (t : ℝ≥0) :
    twoLocusTransition κ t ∘ₘ ν = twoLocusMarginal (κ ∘ₘ ν) t := by
  let E (w : C(ℝ≥0, Fin KA × Fin KB → ℝ)) := w t
  have hE : Measurable E := ContinuousMap.measurable_eval t
  have hMap : (twoLocusTransition κ t).map Subtype.val = κ.map E := by
    ext x B hB
    rw [Kernel.map_apply' _ measurable_subtype_coe _ hB, Kernel.map_apply' _ hE _ hB,
      ← Measure.map_apply measurable_subtype_coe hB, ← Measure.map_apply hE hB]
    exact congrArg (fun M : Measure (Fin KA × Fin KB → ℝ) => M B)
      (twoLocusMarginal_map (hκ x) t)
  change _ = ((κ ∘ₘ ν).map E).comap Subtype.val
  rw [Measure.map_comp _ _ hE, ← hMap, ← Measure.map_comp _ _ measurable_subtype_coe,
    simplexMeasurableEmbedding.comap_map]

theorem IsTwoLocusProcessLaw.marginal_transition
    {θA θB ρ : ℝ} {πA : Fin KA → ℝ} {πB : Fin KB → ℝ} {i₀ : Fin KA} {σ : ℝ}
    {ν : Measure (gameteSimplex KA KB)} {P : Measure C(ℝ≥0, Fin KA × Fin KB → ℝ)}
    (hP : IsTwoLocusProcessLaw θA θB ρ πA πB i₀ σ ν P)
    (κ : Kernel (gameteSimplex KA KB) C(ℝ≥0, Fin KA × Fin KB → ℝ)) [IsMarkovKernel κ]
    (hκ : ∀ x, IsTwoLocusProcessLaw θA θB ρ πA πB i₀ σ (Measure.dirac x) (κ x))
    (s t : ℝ≥0) :
    twoLocusTransition κ t ∘ₘ twoLocusMarginal P s = twoLocusMarginal P (s + t) := by
  let : IsProbabilityMeasure P := hP.isProbabilityMeasure
  let : IsProbabilityMeasure (twoLocusMarginal P s) := twoLocusMarginal_isProbability hP.mem s
  have he := (hP.shift s).unique (IsTwoLocusProcessLaw.of_pathKernel κ hκ)
  rw [twoLocusTransition_comp_eq_marginal (fun x => (hκ x).mem), ← he]
  unfold twoLocusMarginal
  rw [Measure.map_map (ContinuousMap.measurable_eval t) (continuous_twoLocusShift s).measurable]
  rfl

theorem IsProcessStationary.marginal_eq
    {θA θB ρ : ℝ} {πA : Fin KA → ℝ} {πB : Fin KB → ℝ} {i₀ : Fin KA} {σ : ℝ}
    {ν : Measure (gameteSimplex KA KB)} {P : Measure C(ℝ≥0, Fin KA × Fin KB → ℝ)}
    (hP : IsProcessStationary θA θB ρ πA πB i₀ σ ν P) (t : ℝ≥0) :
    twoLocusMarginal P t = ν := by
  rw [twoLocusMarginal, hP.2 t, simplexMeasurableEmbedding.comap_map]

theorem IsProcessStationary.invariant_twoLocusTransition
    {θA θB ρ : ℝ} {πA : Fin KA → ℝ} {πB : Fin KB → ℝ} {i₀ : Fin KA} {σ : ℝ}
    {ν : Measure (gameteSimplex KA KB)} {P : Measure C(ℝ≥0, Fin KA × Fin KB → ℝ)}
    (hP : IsProcessStationary θA θB ρ πA πB i₀ σ ν P)
    (κ : Kernel (gameteSimplex KA KB) C(ℝ≥0, Fin KA × Fin KB → ℝ)) [IsMarkovKernel κ]
    (hκ : ∀ x, IsTwoLocusProcessLaw θA θB ρ πA πB i₀ σ (Measure.dirac x) (κ x))
    (t : ℝ≥0) : twoLocusTransition κ t ∘ₘ ν = ν := by
  simpa only [hP.marginal_eq, zero_add] using hP.1.marginal_transition κ hκ 0 t

theorem IsTwoLocusProcessLaw.marginal_kl_antitone_pair
    {θA θB ρ : ℝ} {πA : Fin KA → ℝ} {πB : Fin KB → ℝ} {i₀ : Fin KA} {σ : ℝ}
    {ν ξ : Measure (gameteSimplex KA KB)} {P Q : Measure C(ℝ≥0, Fin KA × Fin KB → ℝ)}
    (hP : IsTwoLocusProcessLaw θA θB ρ πA πB i₀ σ ν P)
    (hQ : IsTwoLocusProcessLaw θA θB ρ πA πB i₀ σ ξ Q)
    (κ : Kernel (gameteSimplex KA KB) C(ℝ≥0, Fin KA × Fin KB → ℝ)) [IsMarkovKernel κ]
    (hκ : ∀ x, IsTwoLocusProcessLaw θA θB ρ πA πB i₀ σ (Measure.dirac x) (κ x)) :
    Antitone (fun t : ℝ≥0 => klDiv (twoLocusMarginal P t) (twoLocusMarginal Q t)) := by
  intro s t hst
  let : IsProbabilityMeasure P := hP.isProbabilityMeasure
  let : IsProbabilityMeasure Q := hQ.isProbabilityMeasure
  let : IsProbabilityMeasure (twoLocusMarginal P s) := twoLocusMarginal_isProbability hP.mem s
  let : IsProbabilityMeasure (twoLocusMarginal Q s) := twoLocusMarginal_isProbability hQ.mem s
  let : IsMarkovKernel (twoLocusTransition κ (t - s)) :=
    isMarkovKernel_twoLocusTransition (fun x => (hκ x).mem) (t - s)
  have hp := hP.marginal_transition κ hκ s (t - s)
  have hq := hQ.marginal_transition κ hκ s (t - s)
  rw [add_tsub_cancel_of_le hst] at hp hq
  change klDiv (twoLocusMarginal P t) (twoLocusMarginal Q t) ≤ _
  rw [← hp, ← hq]
  exact klDiv_comp_right_le _ _ _

theorem IsProcessStationary.marginal_kl_antitone
    {θA θB ρ : ℝ} {πA : Fin KA → ℝ} {πB : Fin KB → ℝ} {i₀ : Fin KA} {σ : ℝ}
    (hθA : 0 ≤ θA) (hθB : 0 ≤ θB) (hρ : 0 ≤ ρ)
    (hπA0 : ∀ i, 0 ≤ πA i) (hπB0 : ∀ j, 0 ≤ πB j)
    (hπA : ∑ i, πA i = 1) (hπB : ∑ j, πB j = 1)
    {ν ξ : Measure (gameteSimplex KA KB)} {P Q : Measure C(ℝ≥0, Fin KA × Fin KB → ℝ)}
    (hQ : IsProcessStationary θA θB ρ πA πB i₀ σ ξ Q)
    (hP : IsTwoLocusProcessLaw θA θB ρ πA πB i₀ σ ν P) :
    Antitone (fun t : ℝ≥0 => klDiv (twoLocusMarginal P t) ξ) := by
  obtain ⟨κ, hMarkov, hκ⟩ := twoLocus_processPathKernel_exists hθA hθB hρ
    hπA0 hπB0 hπA hπB i₀ σ
  let : IsMarkovKernel κ := hMarkov
  simpa only [hQ.marginal_eq] using hP.marginal_kl_antitone_pair hQ.1 κ hκ

theorem twoLocusTransition_add
    {θA θB ρ : ℝ} {πA : Fin KA → ℝ} {πB : Fin KB → ℝ} {i₀ : Fin KA} {σ : ℝ}
    (κ : Kernel (gameteSimplex KA KB) C(ℝ≥0, Fin KA × Fin KB → ℝ)) [IsMarkovKernel κ]
    (hκ : ∀ x, IsTwoLocusProcessLaw θA θB ρ πA πB i₀ σ (Measure.dirac x) (κ x))
    (s t : ℝ≥0) :
    twoLocusTransition κ (s + t) = twoLocusTransition κ t ∘ₖ twoLocusTransition κ s := by
  ext x B _
  rw [Kernel.comp_apply]
  exact congrArg (fun μ : Measure (gameteSimplex KA KB) => μ B)
    (((hκ x).marginal_transition κ hκ s t).symm)

theorem existsUnique_isTwoLocusProcessLaw
    {θA θB ρ : ℝ} (hθA : 0 ≤ θA) (hθB : 0 ≤ θB) (hρ : 0 ≤ ρ)
    {πA : Fin KA → ℝ} {πB : Fin KB → ℝ}
    (hπA0 : ∀ i, 0 ≤ πA i) (hπB0 : ∀ j, 0 ≤ πB j)
    (hπA : ∑ i, πA i = 1) (hπB : ∑ j, πB j = 1) (i₀ : Fin KA) (σ : ℝ)
    (ν : Measure (gameteSimplex KA KB)) [IsProbabilityMeasure ν] :
    ∃! P, IsTwoLocusProcessLaw θA θB ρ πA πB i₀ σ ν P := by
  obtain ⟨κ, hMarkov, hκ⟩ := twoLocus_processPathKernel_exists hθA hθB hρ
    hπA0 hπB0 hπA hπB i₀ σ
  let : IsMarkovKernel κ := hMarkov
  have hP := IsTwoLocusProcessLaw.of_pathKernel (ν := ν) κ hκ
  exact ⟨_, hP, fun _ hQ => hQ.unique hP⟩

theorem exists_twoLocus_stationary_marginal_kl_antitone
    {θA θB ρ : ℝ} (hθA : 0 ≤ θA) (hθB : 0 ≤ θB) (hρ : 0 ≤ ρ)
    {πA : Fin KA → ℝ} {πB : Fin KB → ℝ}
    (hπA0 : ∀ i, 0 ≤ πA i) (hπB0 : ∀ j, 0 ≤ πB j)
    (hπA : ∑ i, πA i = 1) (hπB : ∑ j, πB j = 1) (i₀ : Fin KA) (σ : ℝ) :
    ∃ (ξ : Measure (gameteSimplex KA KB)) (Q : Measure C(ℝ≥0, Fin KA × Fin KB → ℝ)),
      IsProcessStationary θA θB ρ πA πB i₀ σ ξ Q ∧
        ∀ {ν : Measure (gameteSimplex KA KB)} {P : Measure C(ℝ≥0, Fin KA × Fin KB → ℝ)},
          IsTwoLocusProcessLaw θA θB ρ πA πB i₀ σ ν P →
          Antitone (fun t : ℝ≥0 => klDiv (twoLocusMarginal P t) ξ) := by
  obtain ⟨ξ, Q, hQ⟩ := exists_isProcessStationary hθA hθB hρ hπA0 hπB0 hπA hπB i₀ σ
  exact ⟨ξ, Q, hQ, fun hP => hQ.marginal_kl_antitone hθA hθB hρ hπA0 hπB0 hπA hπB hP⟩

end Rhone.Coalescent
