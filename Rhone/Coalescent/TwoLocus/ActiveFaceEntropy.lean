/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.TwoLocus.FinitePositiveTimeEntropy
public import Rhone.Coalescent.LinkedSelection.SelectedTwoLocusBoundaryEntropy
public import Rhone.Diffusion.TwoLocus.MoranActiveSampling

/-! # Finite positive-time entropy on the active two-locus allele face -/

@[expose] public section

namespace Rhone.Coalescent

open MeasureTheory ProbabilityTheory InformationTheory Diffusion Rhone.Probability
open Set Filter Topology
open scoped NNReal ENNReal

variable {KA KB : ℕ}

private theorem gameteSimplex_embedding :
    MeasurableEmbedding (Subtype.val : gameteSimplex KA KB → Fin KA × Fin KB → ℝ) :=
  MeasurableEmbedding.subtype_coe isCompact_gameteSimplex.isClosed.measurableSet

private theorem klDiv_lift_le
    (x₀ : gameteSimplex KA KB) (p q : ProbabilityMeasure (Fin KA × Fin KB → ℝ))
    (hp : (p : Measure _) (gameteSimplex KA KB) = 1)
    (hq : (q : Measure _) (gameteSimplex KA KB) = 1) :
    klDiv (gameteSimplexProbability p hp).toMeasure (gameteSimplexProbability q hq).toMeasure ≤
      klDiv p.toMeasure q.toMeasure := by
  let f : (Fin KA × Fin KB → ℝ) → gameteSimplex KA KB :=
    Function.extend Subtype.val id (fun _ => x₀)
  have hf : Measurable f := gameteSimplex_embedding.measurable_extend measurable_id measurable_const
  have he : (f ∘ Subtype.val) = id := funext fun x =>
    gameteSimplex_embedding.injective.extend_apply id (fun _ => x₀) x
  have hMap (μ : ProbabilityMeasure (Fin KA × Fin KB → ℝ))
      (hμ : (μ : Measure _) (gameteSimplex KA KB) = 1) :
      (μ : Measure _).map f = (gameteSimplexProbability μ hμ).toMeasure := by
    have hm := congrArg ProbabilityMeasure.toMeasure (gameteSimplexProbability_map μ hμ)
    rw [ProbabilityMeasure.toMeasure_map] at hm
    rw [← hm, Measure.map_map hf measurable_subtype_coe, he, Measure.map_id]
  rw [← hMap p hp, ← hMap q hq]
  exact klDiv_map_le _ _ hf

theorem IsProcessStationary.exists_klDiv_pointStart_le_on_activeFace
    {thetaA thetaB rho : ℝ} (hA : 0 < thetaA) (hB : 0 < thetaB) (hρ : 0 ≤ rho)
    {piA : Fin KA → ℝ} {piB : Fin KB → ℝ} (hπA0 : ∀ i, 0 ≤ piA i) (hπB0 : ∀ j, 0 ≤ piB j)
    (hπA : ∑ i, piA i = 1) (hπB : ∑ j, piB j = 1) {i₀ : Fin KA} {σ : ℝ}
    {π : Measure (gameteSimplex KA KB)} {Q : Measure C(ℝ≥0, Fin KA × Fin KB → ℝ)}
    (hQ : IsProcessStationary thetaA thetaB rho piA piB i₀ σ π Q) :
    ∃ δ ε : ℝ, 0 < δ ∧ δ ≤ 1 ∧ 0 < ε ∧ ε ≤ 1 ∧
      ∀ (x₀ : gameteSimplex KA KB) {P : Measure C(ℝ≥0, Fin KA × Fin KB → ℝ)},
      x₀ ∈ twoLocusActiveAlleleFace piA piB →
      IsTwoLocusProcessLaw thetaA thetaB rho piA piB i₀ σ (Measure.dirac x₀) P →
      ∀ (t : ℝ≥0), 0 < t →
        klDiv (twoLocusMarginal P t) π ≤
          ENNReal.ofReal (-Real.log δ - Real.log ε * (24 * |σ| + 2 + 8 / (t : ℝ))) := by
  classical
  let : IsProbabilityMeasure π := hQ.isStationaryLaw.1
  let piProb : ProbabilityMeasure (gameteSimplex KA KB) := ⟨π, hQ.isStationaryLaw.1⟩
  let QQ : ProbabilityMeasure C(ℝ≥0, Fin KA × Fin KB → ℝ) := ⟨Q, hQ.1.isProbabilityMeasure⟩
  let M (n : ℕ) := n + moranOffset thetaA thetaB rho σ
  have hM0 (n : ℕ) : 0 < M n := moranOffset_pos thetaA thetaB rho σ n
  have hM : Tendsto M atTop atTop := tendsto_add_atTop_nat _
  let q (n : ℕ) : ProbabilityMeasure (MoranPopulation (M n) KA KB) :=
    ⟨moranSamplePopulation (M n) ∘ₘ π, inferInstance⟩
  have hqinit := moranSamplePopulation_mixed_initial_tendsto M hM0 hM piProb
  have hQlaw : IsTwoLocusProcessLaw thetaA thetaB rho piA piB i₀ σ piProb QQ := hQ.1
  have hqPath := moranMixedScaledPathProbability_tendsto hA.le hB.le hρ hπA0 hπB0 hπA hπB i₀ σ
    q hQlaw hqinit
  let activeGametes : Set (Fin KA × Fin KB) := {g | 0 < piA g.1 ∧ 0 < piB g.2}
  have hπFace := hQ.activeAlleleFace_ae hA hB hρ hπA0 hπB0 hπA hπB
  have hπα : ∀ᵐ x ∂π, ∀ g, piA g.1 = 0 ∨ piB g.2 = 0 → x.val g = 0 :=
    hπFace.mono fun x hx => (mem_twoLocusActiveAlleleFace_iff_coordinates x).1 hx
  obtain ⟨ε, hε, hε1, hE⟩ :=
    hQ.isStationaryLaw.exists_active_uniformly_positive_measure hA hB hρ hπA0 hπB0 hπα
  let E : Set (gameteSimplex KA KB) := {x | ∀ g ∈ activeGametes, ε ≤ x.val g}
  have hEpos : 0 < π E := by
    have hs : E = {x | ∀ g, 0 < piA g.1 → 0 < piB g.2 → ε ≤ x.val g} := by
      ext x
      simp [E, activeGametes, and_imp]
    rwa [hs]
  let δ := (π E).toReal
  have hδ : 0 < δ := ENNReal.toReal_pos hEpos.ne' (measure_ne_top _ _)
  have hδ1 : δ ≤ 1 := (ENNReal.toReal_le_toReal (measure_ne_top _ _) ENNReal.one_ne_top).2
    (by simpa only [ENNReal.toReal_one] using prob_le_one (μ := π) (s := E))
  refine ⟨δ, ε, hδ, hδ1, hε, hε1, ?_⟩
  intro x₀ P hx₀ hP t ht
  let PP : ProbabilityMeasure C(ℝ≥0, Fin KA × Fin KB → ℝ) := ⟨P, hP.isProbabilityMeasure⟩
  let ν : ProbabilityMeasure (gameteSimplex KA KB) := diracProba x₀
  have hZero (g : Fin KA × Fin KB) (hg : g ∉ activeGametes) : x₀.val g = 0 := by
    apply (mem_twoLocusActiveAlleleFace_iff_coordinates x₀).1 hx₀
    by_cases ha : 0 < piA g.1
    · have hb : ¬ 0 < piB g.2 := fun hb => hg ⟨ha, hb⟩
      exact Or.inr (le_antisymm (le_of_not_gt hb) (hπB0 _))
    · exact Or.inl (le_antisymm (le_of_not_gt ha) (hπA0 _))
  obtain ⟨v, hvSupport, hv⟩ := exists_moranFreq_tendsto_supported_on M hM0 hM x₀ activeGametes hZero
  let p (n : ℕ) : ProbabilityMeasure (MoranPopulation (M n) KA KB) := diracProba (v n)
  have hpinit : Tendsto (fun n => (p n).map (moranFreq (M n))) atTop (𝓝 (ν.map Subtype.val)) := by
    have he (n : ℕ) : (p n).map (moranFreq (M n)) = diracProba (moranFreq (M n) (v n)) := by
      apply ProbabilityMeasure.toMeasure_injective
      rw [ProbabilityMeasure.toMeasure_map]
      exact Measure.map_dirac' (measurable_of_finite _) _
    have hν : ν.map Subtype.val = diracProba x₀.val := by
      apply ProbabilityMeasure.toMeasure_injective
      rw [ProbabilityMeasure.toMeasure_map]
      exact Measure.map_dirac' measurable_subtype_coe _
    rw [hν]
    simp_rw [he]
    exact (continuous_diracProba.tendsto _).comp hv
  have hPlaw : IsTwoLocusProcessLaw thetaA thetaB rho piA piB i₀ σ ν PP := hP
  have hpPath := moranMixedScaledPathProbability_tendsto hA.le hB.le hρ hπA0 hπB0 hπA hπB i₀ σ
    p hPlaw hpinit
  let R (n : ℕ) := moranMixedGridProbability hA.le hB.le hρ hπA0 hπB0 hπA hπB i₀ σ t n (p n)
  let S (n : ℕ) := moranMixedGridProbability hA.le hB.le hρ hπA0 hπB0 hπA hπB i₀ σ t n (q n)
  have hpR : Tendsto R atTop (𝓝 (PP.map (fun w => w t))) :=
    moranMixedGridProbability_tendsto hA.le hB.le hρ hπA0 hπB0 hπA hπB i₀ σ p hpPath t
  have hqS : Tendsto S atTop (𝓝 (piProb.map Subtype.val)) := by
    have hh := moranMixedGridProbability_tendsto hA.le hB.le hρ hπA0 hπB0 hπA hπB i₀ σ q hqPath t
    have he : QQ.map (fun w => w t) = piProb.map Subtype.val := by
      apply ProbabilityMeasure.toMeasure_injective
      rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map]
      exact hQ.2 t
    simpa only [he] using hh
  have hPfull : (PP.map (fun w => w t) : Measure _) (gameteSimplex KA KB) = 1 := by
    rw [ProbabilityMeasure.toMeasure_map, Measure.map_apply (ContinuousMap.measurable_eval t)
      isCompact_gameteSimplex.isClosed.measurableSet]
    exact (mem_ae_iff_prob_eq_one ((ContinuousMap.measurable_eval t)
      isCompact_gameteSimplex.isClosed.measurableSet)).1 (hP.mem.mono fun w hw => hw t)
  let U := gameteSimplexProbability (PP.map (fun w => w t)) hPfull
  have hU : (U : Measure _) = twoLocusMarginal P t := rfl
  have hR n := moranMixedGridProbability_isSupported hA.le hB.le hρ hπA0 hπB0 hπA hπB i₀ σ
    t n (p n)
  have hS n := moranMixedGridProbability_isSupported hA.le hB.le hρ hπA0 hπB0 hπA hπB i₀ σ
    t n (q n)
  let R' (n : ℕ) := gameteSimplexProbability (R n) (hR n)
  let S' (n : ℕ) := gameteSimplexProbability (S n) (hS n)
  have hpR' : Tendsto R' atTop (𝓝 U) := by
    apply tendsto_gameteSimplexProbability_of_pushforward
    simpa only [R', U, gameteSimplexProbability_map] using hpR
  have hqS' : Tendsto S' atTop (𝓝 piProb) := by
    apply tendsto_gameteSimplexProbability_of_pushforward
    simpa only [S', gameteSimplexProbability_map] using hqS
  let B := ENNReal.ofReal (-Real.log δ - Real.log ε * (24 * |σ| + 2 + 8 / (t : ℝ)))
  have hupper : ∀ᶠ n : ℕ in atTop, klDiv (R' n).toMeasure (S' n).toMeasure ≤ B := by
    filter_upwards [eventually_ge_atTop ⌈2 * (thetaA + thetaB + rho + |σ|)⌉₊] with n hn
    apply (klDiv_lift_le x₀ (R n) (S n) (hR n) (hS n)).trans
    have hl : 2 * (thetaA + thetaB + rho + |σ|) ≤ (M n : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast hn.trans (Nat.le_add_right _ _))
    have hpEq : (R n).toMeasure =
        (moranGridTransition hA.le hB.le hρ hπA0 hπB0 hπA hπB i₀ σ t n (v n)).toMeasure := by
      dsimp only [R]
      rw [moranMixedGridProbability_toMeasure_eq_bind]
      exact Measure.dirac_bind Measurable.of_discrete _
    have hqEq := moranMixedGridProbability_toMeasure_eq_bind hA.le hB.le hρ
      hπA0 hπB0 hπA hπB i₀ σ t n (q n)
    rw [hpEq]
    change klDiv _ (moranMixedGridProbability hA.le hB.le hρ
      hπA0 hπB0 hπA hπB i₀ σ t n (q n)).toMeasure ≤ B
    rw [hqEq]
    let ξ := moranSamplePopulation (M n) ∘ₘ π
    have hMatch (S : Finset (Fin (M n))) :
        ENNReal.ofReal (δ * ε ^ S.card) ≤ ξ (moranMatch S (v n)) := by
      rw [ENNReal.ofReal_mul hδ.le, ENNReal.ofReal_toReal (measure_ne_top π E), mul_comm]
      exact moranSamplePopulation_mixed_match_lower_on π activeGametes S (v n) (hvSupport n) hε.le
    rw [← moranSelectedGridTrace_frequency_eq hA.le hB.le hρ
      hπA0 hπB0 hπA hπB i₀ σ t n (v n)]
    change klDiv _ ((fun x => (moranGridTransition hA.le hB.le hρ
      hπA0 hπB0 hπA hπB i₀ σ t n x).toMeasure) ∘ₘ ξ) ≤ B
    rw [← moranMixedGridTrace_frequency_eq hA.le hB.le hρ hπA0 hπB0 hπA hπB i₀ σ t n ξ]
    exact moranSelectedTraceTime_freq_klDiv_le_of_match (hM0 n) hA.le hB.le hρ
      (le_moranOffset thetaA thetaB rho σ n) hl hπA0 hπB0 hπA hπB i₀ ht ξ (v n)
      hδ hδ1 hε hε1 hMatch
  rw [← hU]
  exact klDiv_le_of_tendsto_probabilityMeasures R' S' U piProb hpR' hqS' B hupper

private theorem klDiv_comp_le_of_ae_simplex_rows
    (K : Kernel (gameteSimplex KA KB) (gameteSimplex KA KB)) [IsMarkovKernel K]
    (μ π : Measure (gameteSimplex KA KB)) [IsProbabilityMeasure μ] [IsProbabilityMeasure π]
    {B : ℝ} (hB : 0 ≤ B) (hK : ∀ᵐ x ∂μ, klDiv (K x) π ≤ ENNReal.ofReal B) :
    klDiv (K ∘ₘ μ) π ≤ ENNReal.ofReal B := by
  apply klDiv_le_of_continuous_klTests
  intro f hf
  let f₀ : BoundedContinuousFunction (gameteSimplex KA KB) ℝ :=
    BoundedContinuousFunction.mkOfCompact ⟨f, hf⟩
  let c := ∫ y, Real.exp (f y) - 1 ∂π
  have hpoint : ∀ᵐ x ∂μ, (∫ y, f y ∂K x) ≤ B + c := by
    filter_upwards [hK] with x hx
    have hh := (ofReal_klTest_le_klDiv (K x) π hf.measurable
      (fun y => f₀.norm_coe_le_norm y)).trans hx
    have he := (ENNReal.ofReal_le_ofReal_iff hB).1 hh
    change (∫ y, f y ∂K x) - c ≤ B at he
    linarith
  have hfi : Integrable f (K ∘ₘ μ) := f₀.integrable (μ := K ∘ₘ μ)
  have hfi' : Integrable f ((K ∘ₖ Kernel.const Unit μ) ()) := by
    rwa [← Measure.comp_eq_comp_const_apply]
  have hcomp : (∫ y, f y ∂(K ∘ₘ μ)) = ∫ x, ∫ y, f y ∂K x ∂μ := by
    rw [Measure.comp_eq_comp_const_apply]
    simpa only [Kernel.const_apply] using Kernel.integral_comp hfi'
  have hIouter : Integrable (fun x => ∫ y, f y ∂K x) μ := by
    simpa only [Kernel.const_apply] using hfi'.integral_comp
  have hI := integral_mono_ae hIouter (integrable_const (B + c))
    hpoint
  rw [← hcomp, integral_const, probReal_univ, one_smul] at hI
  apply ENNReal.ofReal_le_ofReal
  change (∫ y, f y ∂(K ∘ₘ μ)) - c ≤ B
  linarith

theorem IsProcessStationary.exists_klDiv_positive_time_le_on_activeFace
    {thetaA thetaB rho : ℝ} (hA : 0 < thetaA) (hB : 0 < thetaB) (hρ : 0 ≤ rho)
    {piA : Fin KA → ℝ} {piB : Fin KB → ℝ} (hπA0 : ∀ i, 0 ≤ piA i) (hπB0 : ∀ j, 0 ≤ piB j)
    (hπA : ∑ i, piA i = 1) (hπB : ∑ j, piB j = 1) {i₀ : Fin KA} {σ : ℝ}
    {π : Measure (gameteSimplex KA KB)} {Q : Measure C(ℝ≥0, Fin KA × Fin KB → ℝ)}
    (hQ : IsProcessStationary thetaA thetaB rho piA piB i₀ σ π Q) :
    ∃ δ ε : ℝ, 0 < δ ∧ δ ≤ 1 ∧ 0 < ε ∧ ε ≤ 1 ∧
      ∀ {ν : Measure (gameteSimplex KA KB)} {P : Measure C(ℝ≥0, Fin KA × Fin KB → ℝ)},
      (∀ᵐ x ∂ν, x ∈ twoLocusActiveAlleleFace piA piB) →
      IsTwoLocusProcessLaw thetaA thetaB rho piA piB i₀ σ ν P →
      ∀ (t : ℝ≥0), 0 < t →
        klDiv (twoLocusMarginal P t) π ≤
          ENNReal.ofReal (-Real.log δ - Real.log ε * (24 * |σ| + 2 + 8 / (t : ℝ))) := by
  obtain ⟨δ, ε, hδ, hδ1, hε, hε1, hrows⟩ :=
    hQ.exists_klDiv_pointStart_le_on_activeFace hA hB hρ hπA0 hπB0 hπA hπB
  obtain ⟨κ, hκm, hκ⟩ := twoLocus_processPathKernel_exists hA.le hB.le hρ
    hπA0 hπB0 hπA hπB i₀ σ
  let : IsMarkovKernel κ := hκm
  let : IsProbabilityMeasure π := hQ.isStationaryLaw.1
  refine ⟨δ, ε, hδ, hδ1, hε, hε1, ?_⟩
  intro ν P hνFace hP t ht
  let : IsProbabilityMeasure P := hP.isProbabilityMeasure
  let : IsProbabilityMeasure ν := ⟨by
    have h := congrArg (fun μ : Measure (Fin KA × Fin KB → ℝ) => μ univ) hP.initial
    rw [Measure.map_apply (ContinuousMap.measurable_eval 0) MeasurableSet.univ,
      Measure.map_apply measurable_subtype_coe MeasurableSet.univ,
      preimage_univ, preimage_univ, measure_univ] at h
    exact h.symm⟩
  let : IsMarkovKernel (twoLocusTransition κ t) :=
    isMarkovKernel_twoLocusTransition (fun x => (hκ x).mem) t
  have h0 : twoLocusMarginal P 0 = ν := by
    rw [twoLocusMarginal, hP.initial, gameteSimplex_embedding.comap_map]
  have hm := hP.marginal_transition κ hκ 0 t
  rw [h0, zero_add] at hm
  rw [← hm]
  have ht0 : (0 : ℝ) < t := ht
  have hpos : 0 ≤ -Real.log δ - Real.log ε * (24 * |σ| + 2 + 8 / (t : ℝ)) := by
    rw [sub_eq_add_neg, ← neg_mul]
    have hδlog := neg_nonneg.mpr (Real.log_nonpos hδ.le hδ1)
    have hεlog := neg_nonneg.mpr (Real.log_nonpos hε.le hε1)
    positivity
  exact klDiv_comp_le_of_ae_simplex_rows (twoLocusTransition κ t) ν π hpos
    (hνFace.mono fun x hx => hrows x hx (hκ x) t ht)

theorem IsProcessStationary.klDiv_ne_top_iff_initial_activeAlleleFace
    {thetaA thetaB rho : ℝ} (hA : 0 < thetaA) (hB : 0 < thetaB) (hρ : 0 ≤ rho)
    {piA : Fin KA → ℝ} {piB : Fin KB → ℝ} (hπA0 : ∀ i, 0 ≤ piA i) (hπB0 : ∀ j, 0 ≤ piB j)
    (hπA : ∑ i, piA i = 1) (hπB : ∑ j, piB j = 1) {i₀ : Fin KA} {σ : ℝ}
    {π ν : Measure (gameteSimplex KA KB)} {P Q : Measure C(ℝ≥0, Fin KA × Fin KB → ℝ)}
    (hQ : IsProcessStationary thetaA thetaB rho piA piB i₀ σ π Q)
    (hP : IsTwoLocusProcessLaw thetaA thetaB rho piA piB i₀ σ ν P)
    {t : ℝ≥0} (ht : 0 < t) :
    klDiv (twoLocusMarginal P t) π ≠ ∞ ↔
      ∀ᵐ x ∂ν, x ∈ twoLocusActiveAlleleFace piA piB := by
  constructor
  · intro hKL
    by_contra hν
    apply hKL
    apply hQ.klDiv_top_of_initial_activeAlleleFace_compl hP hA hB hρ hπA0 hπB0 hπA hπB _ t
    exact fun hz => hν (ae_iff.mpr hz)
  · intro hν
    obtain ⟨δ, ε, _, _, _, _, hKL⟩ :=
      hQ.exists_klDiv_positive_time_le_on_activeFace hA hB hρ hπA0 hπB0 hπA hπB
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hKL hν hP t ht)

end Rhone.Coalescent
