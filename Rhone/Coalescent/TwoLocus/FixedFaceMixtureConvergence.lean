/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.TwoLocus.FixedFaceConvergence
public import Rhone.Coalescent.TwoLocus.ZeroMutationAbsorption
public import Rhone.Coalescent.TwoLocus.ZeroMutationMixtures
public import Rhone.Probability.ProbabilityTotalVariation

/-! # Convergence to the mixture of eventual fixed-allele laws -/

@[expose] public section

namespace Rhone.Coalescent

open MeasureTheory ProbabilityTheory Diffusion Set Filter Topology Finset Function
open scoped NNReal ENNReal

private theorem finite_face_mixture_event_discrepancy
    {α ι : Type*} [MeasurableSpace α] [Fintype ι]
    (F : ι → Set α) (hF : ∀ i, MeasurableSet (F i)) (hdisj : Pairwise (Disjoint on F))
    (K : Kernel α α) [IsMarkovKernel K] (μ : Measure α) [IsProbabilityMeasure μ]
    (π : ι → Measure α) (hπ : ∀ i, IsProbabilityMeasure (π i))
    (w : ι → ℝ≥0∞) (hw : ∑ i, w i = 1) (hweights : ∀ i, μ (F i) ≤ w i)
    {ε : ℝ} (hε : 0 ≤ ε) (E : Set α) (hE : MeasurableSet E)
    (hrows : ∀ i x, x ∈ F i → |(K x).real E - (π i).real E| ≤ ε) :
    |(K ∘ₘ μ).real E - (∑ i, w i • π i).real E| ≤ ε + 2 * μ.real (⋃ i, F i)ᶜ := by
  classical
  let A := ⋃ i, F i
  have hA : MeasurableSet A := MeasurableSet.iUnion hF
  let g (i : ι) : α → ℝ := (F i).indicator (fun _ => (π i).real E)
  let f (x : α) : ℝ := (K x).real E
  let G (x : α) : ℝ := ∑ i, g i x
  have hf (x : α) : f x ∈ Icc (0 : ℝ) 1 := ⟨measureReal_nonneg, measureReal_le_one⟩
  have hπE (i : ι) : (π i).real E ∈ Icc (0 : ℝ) 1 := by
    let := hπ i
    exact ⟨measureReal_nonneg, measureReal_le_one⟩
  have hfMeas : Measurable f := ENNReal.measurable_toReal.comp (K.measurable_coe hE)
  have hfi : Integrable f μ := by
    refine Integrable.of_bound hfMeas.aestronglyMeasurable 1 (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hf x).1]
    exact (hf x).2
  have hgi (i : ι) : Integrable (g i) μ := (integrable_const _).indicator (hF i)
  have hGi : Integrable G μ := integrable_finsetSum _ fun i _ => hgi i
  have hfa : (K ∘ₘ μ).real E = ∫ x, f x ∂μ := by
    rw [Measure.real, Measure.bind_apply hE K.aemeasurable]
    exact (integral_toReal (K.measurable_coe hE).aemeasurable
      (Eventually.of_forall fun x => measure_lt_top (K x) E)).symm
  have hGa : (∫ x, G x ∂μ) = ∑ i, μ.real (F i) * (π i).real E := by
    rw [integral_finsetSum _ (fun i _ => hgi i)]
    exact sum_congr rfl fun i _ => by
      rw [show g i = (F i).indicator (fun _ => (π i).real E) from rfl,
        integral_indicator_const _ (hF i), smul_eq_mul]
  let c : α → ℝ := Aᶜ.indicator fun _ => 1
  have hci : Integrable c μ := (integrable_const _).indicator hA.compl
  have hpoint (x : α) : |f x - G x| ≤ ε + c x := by
    by_cases hx : x ∈ A
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hx
      have hnot (j : ι) (hj : j ≠ i) : x ∉ F j :=
        fun h => (Set.disjoint_left.1 (hdisj hj)) h hi
      have hGx : G x = (π i).real E := by
        rw [show G x = ∑ j, g j x from rfl,
          sum_eq_single i (fun j _ hj => indicator_of_notMem (hnot j hj) _)
            (fun hn => (hn (mem_univ i)).elim), indicator_of_mem hi]
      have hn : x ∉ Aᶜ := fun hh => hh hx
      have hc : c x = 0 := indicator_of_notMem hn _
      rw [hGx, hc, add_zero]
      exact hrows i x hi
    · have hGx : G x = 0 := by
        dsimp only [G, g]
        apply sum_eq_zero
        intro i _
        exact indicator_of_notMem (fun hi => hx (mem_iUnion.2 ⟨i, hi⟩)) _
      have hc : c x = 1 := indicator_of_mem hx _
      rw [hGx, hc, sub_zero, abs_of_nonneg (hf x).1]
      linarith only [(hf x).2, hε]
  have herror : |(K ∘ₘ μ).real E - ∑ i, μ.real (F i) * (π i).real E| ≤ ε + μ.real Aᶜ := by
    rw [hfa, ← hGa, ← integral_sub hfi hGi]
    apply (abs_integral_le_integral_abs).trans
    calc
      _ ≤ ∫ x, ε + c x ∂μ :=
        integral_mono (hfi.sub hGi).abs ((integrable_const _).add hci) hpoint
      _ = _ := by
        rw [integral_add (integrable_const _) hci, integral_const, probReal_univ, one_smul,
          show c = Aᶜ.indicator (fun _ => (1 : ℝ)) from rfl,
          integral_indicator_const _ hA.compl, smul_eq_mul, mul_one]
  have hwt (i : ι) : w i ≠ ∞ := by
    have h : w i ≤ 1 := hw ▸ single_le_sum (f := w) (fun _ _ => bot_le) (mem_univ i)
    exact ne_top_of_le_ne_top ENNReal.one_ne_top h
  have hwreal : ∑ i, (w i).toReal = 1 := by
    rw [← ENNReal.toReal_sum (fun i _ => hwt i), hw, ENNReal.toReal_one]
  have hFreal : μ.real A = ∑ i, μ.real (F i) := by
    rw [Measure.real, show A = ⋃ i, F i from rfl, measure_iUnion hdisj hF, tsum_fintype,
      ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _)]
    rfl
  have htarget : (∑ i, w i • π i).real E = ∑ i, (w i).toReal * (π i).real E := by
    rw [Measure.real, Measure.finsetSum_apply _ _ E, ENNReal.toReal_sum]
    · simp only [Measure.smul_apply, smul_eq_mul, ENNReal.toReal_mul, Measure.real]
    · intro i _
      let := hπ i
      simpa only [Measure.smul_apply, smul_eq_mul] using
        ENNReal.mul_ne_top (hwt i) (measure_ne_top (π i) E)
  have hplus (i : ι) : 0 ≤ (w i).toReal - μ.real (F i) :=
    sub_nonneg.mpr (ENNReal.toReal_mono (hwt i) (hweights i))
  have hweight_error :
      |(∑ i, μ.real (F i) * (π i).real E) - (∑ i, w i • π i).real E| ≤ μ.real Aᶜ := by
    rw [abs_sub_comm, htarget]
    have hdiff : (∑ i, (w i).toReal * (π i).real E) - (∑ i, μ.real (F i) * (π i).real E) =
        ∑ i, ((w i).toReal - μ.real (F i)) * (π i).real E := by
      rw [← sum_sub_distrib]
      exact sum_congr rfl fun i _ => by ring
    rw [hdiff, abs_of_nonneg (sum_nonneg fun i _ => mul_nonneg (hplus i) (hπE i).1)]
    calc
      _ ≤ ∑ i, ((w i).toReal - μ.real (F i)) := sum_le_sum fun i _ =>
        mul_le_of_le_one_right (hplus i) (hπE i).2
      _ = μ.real Aᶜ := by
        rw [sum_sub_distrib, hwreal, ← hFreal]
        linarith only [measureReal_add_measureReal_compl (μ := μ) hA,
          show μ.real univ = 1 from probReal_univ]
  exact (abs_sub_le _ _ _).trans (by linarith only [herror, hweight_error])

variable {KA KB : ℕ} {θA θB ρ : ℝ} {πA : Fin KA → ℝ} {πB : Fin KB → ℝ}
variable {i₀ : Fin KA} {σ : ℝ} {ν : Measure (gameteSimplex KA KB)}
variable {P : Measure C(ℝ≥0, Fin KA × Fin KB → ℝ)}

def twoLocusEventuallyInAlleleFace (F : Set (gameteSimplex KA KB)) :
    Set C(ℝ≥0, Fin KA × Fin KB → ℝ) :=
  {w | ∃ n : ℕ, ∀ t : ℝ≥0, w ((n : ℝ≥0) + t) ∈ Subtype.val '' F}

theorem measurableSet_twoLocusEventuallyInAlleleFace {F : Set (gameteSimplex KA KB)}
    (hF : IsClosed F) : MeasurableSet (twoLocusEventuallyInAlleleFace F) := by
  have himage : IsClosed (Subtype.val '' F) :=
    (hF.isCompact.image continuous_subtype_val).isClosed
  have hEq : twoLocusEventuallyInAlleleFace F =
      ⋃ n : ℕ, {w | ∀ t : ℝ≥0, w ((n : ℝ≥0) + t) ∈ Subtype.val '' F} := by
    ext w
    simp [twoLocusEventuallyInAlleleFace]
  rw [hEq]
  apply MeasurableSet.iUnion
  intro n
  rw [Set.ofPred_forall]
  exact (isClosed_iInter fun t => himage.preimage (continuous_eval_const _)).measurableSet

private theorem disjoint_twoLocusEventuallyInAlleleFace
    {F G : Set (gameteSimplex KA KB)} (h : Disjoint F G) :
    Disjoint (twoLocusEventuallyInAlleleFace F) (twoLocusEventuallyInAlleleFace G) := by
  refine Set.disjoint_left.2 fun w hw hw' => ?_
  obtain ⟨n, hn⟩ := hw
  obtain ⟨m, hm⟩ := hw'
  obtain ⟨x, hx, hxe⟩ := hn (m : ℝ≥0)
  obtain ⟨y, hy, hye⟩ := hm (n : ℝ≥0)
  have hxy : x = y := Subtype.ext (hxe.trans ((by rw [add_comm] :
    w ((n : ℝ≥0) + m) = w ((m : ℝ≥0) + n)).trans hye.symm))
  exact (Set.disjoint_left.1 h) hx (hxy.symm ▸ hy)

private theorem marginal_apply_eq_path_event
    (F : Set (gameteSimplex KA KB)) (hF : MeasurableSet F) (s : ℝ≥0) :
    twoLocusMarginal P s F = P {w | w s ∈ Subtype.val '' F} := by
  have hEmb : MeasurableEmbedding (Subtype.val : gameteSimplex KA KB → Fin KA × Fin KB → ℝ) :=
    MeasurableEmbedding.subtype_coe isCompact_gameteSimplex.isClosed.measurableSet
  rw [twoLocusMarginal, hEmb.comap_apply _ F,
    Measure.map_apply (ContinuousMap.measurable_eval s) (hEmb.measurableSet_image' hF)]
  rfl

private theorem marginal_isProbability_of_law
    (hP : IsTwoLocusProcessLaw θA θB ρ πA πB i₀ σ ν P) (s : ℝ≥0) :
    IsProbabilityMeasure (twoLocusMarginal P s) := by
  let : IsProbabilityMeasure P := hP.isProbabilityMeasure
  refine ⟨?_⟩
  rw [marginal_apply_eq_path_event univ MeasurableSet.univ s, Set.image_univ, Subtype.range_coe]
  exact (mem_ae_iff_prob_eq_one (isCompact_gameteSimplex.isClosed.measurableSet.preimage
    (ContinuousMap.measurable_eval s))).1 (hP.mem.mono fun w hw => hw s)

private theorem marginal_compl_eq_unfixed_event
    (hP : IsTwoLocusProcessLaw θA θB ρ πA πB i₀ σ ν P)
    {ι : Type*} [Countable ι] (F : ι → Set (gameteSimplex KA KB))
    (hF : ∀ i, IsClosed (F i)) (s : ℝ≥0) :
    twoLocusMarginal P s (⋃ i, F i)ᶜ = P {w | w s ∉ ⋃ i, Subtype.val '' F i} := by
  let : IsProbabilityMeasure P := hP.isProbabilityMeasure
  let : IsProbabilityMeasure (twoLocusMarginal P s) := marginal_isProbability_of_law hP s
  let A := ⋃ i, F i
  have hA : MeasurableSet A := MeasurableSet.iUnion fun i => (hF i).measurableSet
  have hB : MeasurableSet {w : C(ℝ≥0, Fin KA × Fin KB → ℝ) | w s ∈ Subtype.val '' A} := by
    have hEmb : MeasurableEmbedding (Subtype.val : gameteSimplex KA KB → Fin KA × Fin KB → ℝ) :=
      MeasurableEmbedding.subtype_coe isCompact_gameteSimplex.isClosed.measurableSet
    exact (hEmb.measurableSet_image' hA).preimage (ContinuousMap.measurable_eval s)
  change twoLocusMarginal P s Aᶜ = _
  rw [prob_compl_eq_one_sub hA, marginal_apply_eq_path_event A hA s, ← prob_compl_eq_one_sub hB]
  simp only [A, Set.image_iUnion]
  rfl

private theorem path_face_weights
    {ι : Type*} [Fintype ι] [IsProbabilityMeasure P] (F : ι → Set (gameteSimplex KA KB))
    (hF : ∀ i, IsClosed (F i)) (hdisj : Pairwise (Disjoint on F))
    (hstay : ∀ (s : ℝ≥0) i, ∀ᵐ w ∂P,
      w s ∈ Subtype.val '' F i → ∀ t : ℝ≥0, w (s + t) ∈ Subtype.val '' F i)
    (hcover : ∀ᵐ w ∂P, ∃ i, w ∈ twoLocusEventuallyInAlleleFace (F i)) :
    (∑ i, P (twoLocusEventuallyInAlleleFace (F i))) = 1 ∧
      ∀ (s : ℝ≥0) i, twoLocusMarginal P s (F i) ≤ P (twoLocusEventuallyInAlleleFace (F i)) := by
  have hMeas : ∀ i, MeasurableSet (twoLocusEventuallyInAlleleFace (F i)) :=
    fun i => measurableSet_twoLocusEventuallyInAlleleFace (hF i)
  have hAE : ∀ᵐ w ∂P, w ∈ ⋃ i, twoLocusEventuallyInAlleleFace (F i) :=
    hcover.mono fun _ hw => mem_iUnion.2 hw
  have hu := (mem_ae_iff_prob_eq_one (MeasurableSet.iUnion hMeas)).1 hAE
  rw [measure_iUnion (fun _ _ hij => disjoint_twoLocusEventuallyInAlleleFace (hdisj hij))
    hMeas, tsum_fintype] at hu
  refine ⟨hu, fun s i => ?_⟩
  rw [marginal_apply_eq_path_event (F i) (hF i).measurableSet s]
  apply measure_mono_ae
  filter_upwards [hstay s i] with w hw hx
  obtain ⟨n, hn⟩ := exists_nat_ge (s : ℝ)
  have hsn : s ≤ (n : ℝ≥0) := by exact_mod_cast hn
  refine ⟨n, fun t => ?_⟩
  have he : s + ((n : ℝ≥0) - s + t) = (n : ℝ≥0) + t := by
    rw [← add_assoc, add_comm s, tsub_add_cancel_of_le hsn]
  exact he ▸ hw hx ((n : ℝ≥0) - s + t)

private theorem measure_real_off_le_of_time_mul
    {m : ℕ} {s : ℝ≥0} (hs : 0 < s) {d : ℕ} {u : ℝ≥0∞}
    (h : (s : ℝ≥0∞) * u ≤ (m : ℝ≥0∞) * (ENNReal.ofReal ((1 / 2 : ℝ) ^ (d + 2)))⁻¹) :
    u.toReal ≤ (m : ℝ) * 2 ^ (d + 2) / (s : ℝ) := by
  have hfin : (m : ℝ≥0∞) * (ENNReal.ofReal ((1 / 2 : ℝ) ^ (d + 2)))⁻¹ ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.inv_ne_top.mpr
      (ENNReal.ofReal_pos.mpr (by positivity)).ne')
  have hh := ENNReal.toReal_mono hfin h
  have hpow : ((1 / 2 : ℝ) ^ (d + 2))⁻¹ = (2 : ℝ) ^ (d + 2) := by
    rw [← inv_pow]
    norm_num
  simp only [ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.toReal_natCast, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (d + 2)), hpow] at hh
  exact (le_div_iff₀ (show (0 : ℝ) < (s : ℝ) from hs)).2 (by linarith only [hh])

private theorem eventTV_tendsto_zero_of_split_bound {α : Type*} [MeasurableSpace α]
    (μ : ℝ≥0 → Measure α) (ζ : Measure α) (τ : ℝ≥0) (C : ℝ)
    (h : ∀ (s t : ℝ≥0) (n : ℕ), 0 < s → n • τ ≤ t → ∀ E, MeasurableSet E →
      |(μ (s + t)).real E - ζ.real E| ≤ (1 / 2 : ℝ) ^ n + C / (s : ℝ)) :
    Tendsto (fun t => Rhone.Probability.eventTV (μ t) ζ) atTop (𝓝 0) := by
  apply ENNReal.tendsto_atTop_zero.2
  intro ε hε
  let q : ℝ≥0∞ := min ε 1
  have hq : 0 < q := lt_min hε zero_lt_one
  have hqt : q ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
  let δ := q.toReal
  have hδ : 0 < δ := ENNReal.toReal_pos hq.ne' hqt
  have hhalf : 0 < δ / 2 := half_pos hδ
  have htPow : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  obtain ⟨n, hn⟩ := (htPow.eventually (gt_mem_nhds hhalf)).exists
  obtain ⟨m, hm⟩ := exists_nat_gt (max 0 (C / (δ / 2)))
  let s : ℝ≥0 := m
  have hsR : (0 : ℝ) < (s : ℝ) := (le_max_left _ _).trans_lt hm
  have hs : 0 < s := hsR
  have hC : C / (s : ℝ) < δ / 2 := by
    apply (div_lt_iff₀ hsR).2
    simpa only [s, NNReal.coe_natCast, mul_comm] using
      (div_lt_iff₀ hhalf).1 ((le_max_right _ _).trans_lt hm)
  refine ⟨s + n • τ, fun t ht => ?_⟩
  have hst : s ≤ t := (le_add_right le_rfl).trans ht
  have hnτ : n • τ ≤ t - s := by
    have hh := tsub_le_tsub_right ht s
    rwa [add_comm s, add_tsub_cancel_right] at hh
  apply (Rhone.Probability.eventTV_le_iff _ _ _).2
  intro E hE
  have hh := h s (t - s) n hs hnτ E hE
  rw [add_tsub_cancel_of_le hst] at hh
  have hVal : |(μ t).real E - ζ.real E| ≤ δ := by linarith only [hh, hn, hC]
  exact (ENNReal.ofReal_le_ofReal hVal).trans (by
    rw [ENNReal.ofReal_toReal hqt]
    exact min_le_left _ _)

theorem IsTwoLocusProcessLaw.converges_to_eventual_fixedAFace_mixture
    (hP : IsTwoLocusProcessLaw 0 θB ρ πA πB i₀ σ ν P)
    (hθB : 0 < θB) (hρ : 0 ≤ ρ)
    (hπA0 : ∀ i, 0 ≤ πA i) (hπB0 : ∀ j, 0 ≤ πB j)
    (hπA : ∑ i, πA i = 1) (hπB : ∑ j, πB j = 1) :
    let w (a : Fin KA) := P (twoLocusEventuallyInAlleleFace (twoLocusFixedAFace a))
    let τ := twoLocusSelectedMinorizationLag 1 θB σ
    ∃ π : Fin KA → Measure (gameteSimplex KA KB),
      (∀ a, (∃ Q : Measure C(ℝ≥0, Fin KA × Fin KB → ℝ),
        IsProcessStationary 0 θB ρ πA πB i₀ σ (π a) Q) ∧
        ∀ᵐ x ∂π a, x ∈ twoLocusFixedAFace a) ∧
      (∑ a, w a) = 1 ∧
      (∃ Q : Measure C(ℝ≥0, Fin KA × Fin KB → ℝ),
        IsProcessStationary 0 θB ρ πA πB i₀ σ (∑ a, w a • π a) Q) ∧
      (∀ (d : ℕ), |σ| ≤ (d + 1 : ℝ) / 2 → ∀ (s t : ℝ≥0) (n : ℕ),
        0 < s → n • τ ≤ t → ∀ E : Set (gameteSimplex KA KB), MeasurableSet E →
        |(twoLocusMarginal P (s + t)).real E - (∑ a, w a • π a).real E| ≤
          (1 / 2 : ℝ) ^ n + 2 * ((KA : ℝ) * 2 ^ (d + 2) / (s : ℝ))) ∧
      Tendsto (fun t => Rhone.Probability.eventTV (twoLocusMarginal P t) (∑ a, w a • π a))
        atTop (𝓝 0) := by
  classical
  dsimp only
  let F (a : Fin KA) := twoLocusFixedAFace (KB := KB) a
  let w (a : Fin KA) := P (twoLocusEventuallyInAlleleFace (F a))
  let : IsProbabilityMeasure P := hP.isProbabilityMeasure
  obtain ⟨κ, hMarkov, hκ⟩ := twoLocus_processPathKernel_exists le_rfl hθB.le hρ
    hπA0 hπB0 hπA hπB i₀ σ
  let : IsMarkovKernel κ := hMarkov
  have hF (a : Fin KA) : IsClosed (F a) := isClosed_twoLocusFixedAFace a
  have hdisj : Pairwise (Disjoint on F) := fun _ _ => disjoint_twoLocusFixedAFace
  have hstay := hP.fixedAFace_absorbing_from_time_of_zero_mutation κ hκ hπB
  have hcover : ∀ᵐ u ∂P, ∃ a, u ∈ twoLocusEventuallyInAlleleFace (F a) :=
    (hP.eventually_forever_fixedA_of_zero_mutation hθB.le hρ hπA0 hπB0 hπA hπB).mono
      fun _ ⟨n, a, ha⟩ => ⟨a, n, ha⟩
  have hweights := path_face_weights F hF hdisj hstay hcover
  have hex (a : Fin KA) : ∃ (μ : Measure (gameteSimplex KA KB))
      (Q : Measure C(ℝ≥0, Fin KA × Fin KB → ℝ)),
      IsProcessStationary 0 θB ρ πA πB i₀ σ μ Q ∧ ∀ᵐ x ∂μ, x ∈ F a :=
    exists_isProcessStationary_on_fixedAFace_of_zero_mutation hθB hρ hπB0 hπB a
  choose π Q hπ hπF using hex
  have hstat := exists_isProcessStationary_weighted_sum w hweights.1 le_rfl hθB.le hρ
    hπA0 hπB0 hπA hπB π Q hπ
  have hBound (d : ℕ) (hd : |σ| ≤ (d + 1 : ℝ) / 2)
      (s t : ℝ≥0) (n : ℕ) (hs : 0 < s)
      (ht : n • twoLocusSelectedMinorizationLag 1 θB σ ≤ t)
      (E : Set (gameteSimplex KA KB)) (hE : MeasurableSet E) :
      |(twoLocusMarginal P (s + t)).real E - (∑ a, w a • π a).real E| ≤
        (1 / 2 : ℝ) ^ n + 2 * ((KA : ℝ) * 2 ^ (d + 2) / (s : ℝ)) := by
    let μ := twoLocusMarginal P s
    let K := twoLocusTransition κ t
    let : IsProbabilityMeasure μ := marginal_isProbability_of_law hP s
    let : IsMarkovKernel K := isMarkovKernel_twoLocusTransition (fun x => (hκ x).mem) t
    have hrow (a : Fin KA) (x : gameteSimplex KA KB) (hx : x ∈ F a) :
        |(K x).real E - (π a).real E| ≤ (1 / 2 : ℝ) ^ n := by
      exact ((hπ a).fixedAFace_geometric_marginals (hκ x) hθB hρ hπB0 hπB a (hπF a)
        ((ae_dirac_iff (hF a).measurableSet).2 hx)).1 n t ht E
    have h := finite_face_mixture_event_discrepancy F (fun i => (hF i).measurableSet) hdisj K μ
      π (fun i => (hπ i).isStationaryLaw.1) w hweights.1 (hweights.2 s) (by positivity) E hE hrow
    have hl := hP.time_mul_unfixedA_mass_le_of_zero_mutation κ hκ hπB d hd s
    rw [← marginal_compl_eq_unfixed_event hP F hF s] at hl
    have hLeak : μ.real (⋃ a, F a)ᶜ ≤ (KA : ℝ) * 2 ^ (d + 2) / (s : ℝ) :=
      measure_real_off_le_of_time_mul hs hl
    change |(twoLocusMarginal P (s + t)).real E - (∑ a, w a • π a).real E| ≤ _
    rw [← hP.marginal_transition κ hκ s t]
    exact h.trans (by linarith only [hLeak])
  refine ⟨π, (fun a => ⟨⟨Q a, hπ a⟩, hπF a⟩), hweights.1, hstat, hBound, ?_⟩
  obtain ⟨d, hd⟩ := exists_nat_ge (2 * |σ|)
  have hd' : |σ| ≤ (d + 1 : ℝ) / 2 := by linarith
  apply eventTV_tendsto_zero_of_split_bound _ _ (twoLocusSelectedMinorizationLag 1 θB σ)
    (2 * ((KA : ℝ) * 2 ^ (d + 2)))
  intro s t n hs ht E hE
  simpa only [mul_div_assoc] using hBound d hd' s t n hs ht E hE

theorem IsTwoLocusProcessLaw.converges_to_eventual_fixedBFace_mixture
    (hP : IsTwoLocusProcessLaw θA 0 ρ πA πB i₀ σ ν P)
    (hθA : 0 < θA) (hρ : 0 ≤ ρ)
    (hπA0 : ∀ i, 0 ≤ πA i) (hπB0 : ∀ j, 0 ≤ πB j)
    (hπA : ∑ i, πA i = 1) (hπB : ∑ j, πB j = 1) :
    let w (a : Fin KB) := P (twoLocusEventuallyInAlleleFace (twoLocusFixedBFace a))
    let τ := twoLocusSelectedMinorizationLag θA 1 σ
    ∃ π : Fin KB → Measure (gameteSimplex KA KB),
      (∀ a, (∃ Q : Measure C(ℝ≥0, Fin KA × Fin KB → ℝ),
        IsProcessStationary θA 0 ρ πA πB i₀ σ (π a) Q) ∧
        ∀ᵐ x ∂π a, x ∈ twoLocusFixedBFace a) ∧
      (∑ a, w a) = 1 ∧
      (∃ Q : Measure C(ℝ≥0, Fin KA × Fin KB → ℝ),
        IsProcessStationary θA 0 ρ πA πB i₀ σ (∑ a, w a • π a) Q) ∧
      (∀ (d : ℕ), |σ| ≤ (d + 1 : ℝ) / 2 → ∀ (s t : ℝ≥0) (n : ℕ),
        0 < s → n • τ ≤ t → ∀ E : Set (gameteSimplex KA KB), MeasurableSet E →
        |(twoLocusMarginal P (s + t)).real E - (∑ a, w a • π a).real E| ≤
          (1 / 2 : ℝ) ^ n + 2 * ((KB : ℝ) * 2 ^ (d + 2) / (s : ℝ))) ∧
      Tendsto (fun t => Rhone.Probability.eventTV (twoLocusMarginal P t) (∑ a, w a • π a))
        atTop (𝓝 0) := by
  classical
  dsimp only
  let F (a : Fin KB) := twoLocusFixedBFace (KA := KA) a
  let w (a : Fin KB) := P (twoLocusEventuallyInAlleleFace (F a))
  let : IsProbabilityMeasure P := hP.isProbabilityMeasure
  obtain ⟨κ, hMarkov, hκ⟩ := twoLocus_processPathKernel_exists hθA.le le_rfl hρ
    hπA0 hπB0 hπA hπB i₀ σ
  let : IsMarkovKernel κ := hMarkov
  have hF (a : Fin KB) : IsClosed (F a) := isClosed_twoLocusFixedBFace a
  have hdisj : Pairwise (Disjoint on F) := fun _ _ => disjoint_twoLocusFixedBFace
  have hstay := hP.fixedBFace_absorbing_from_time_of_zero_mutation κ hκ hπA
  have hcover : ∀ᵐ u ∂P, ∃ a, u ∈ twoLocusEventuallyInAlleleFace (F a) :=
    (hP.eventually_forever_fixedB_of_zero_mutation hθA.le hρ hπA0 hπB0 hπA hπB).mono
      fun _ ⟨n, a, ha⟩ => ⟨a, n, ha⟩
  have hweights := path_face_weights F hF hdisj hstay hcover
  have hex (a : Fin KB) : ∃ (μ : Measure (gameteSimplex KA KB))
      (Q : Measure C(ℝ≥0, Fin KA × Fin KB → ℝ)),
      IsProcessStationary θA 0 ρ πA πB i₀ σ μ Q ∧ ∀ᵐ x ∂μ, x ∈ F a :=
    exists_isProcessStationary_on_fixedBFace_of_zero_mutation hθA hρ hπA0 hπA a
  choose π Q hπ hπF using hex
  have hstat := exists_isProcessStationary_weighted_sum w hweights.1 hθA.le le_rfl hρ
    hπA0 hπB0 hπA hπB π Q hπ
  have hBound (d : ℕ) (hd : |σ| ≤ (d + 1 : ℝ) / 2)
      (s t : ℝ≥0) (n : ℕ) (hs : 0 < s)
      (ht : n • twoLocusSelectedMinorizationLag θA 1 σ ≤ t)
      (E : Set (gameteSimplex KA KB)) (hE : MeasurableSet E) :
      |(twoLocusMarginal P (s + t)).real E - (∑ a, w a • π a).real E| ≤
        (1 / 2 : ℝ) ^ n + 2 * ((KB : ℝ) * 2 ^ (d + 2) / (s : ℝ)) := by
    let μ := twoLocusMarginal P s
    let K := twoLocusTransition κ t
    let : IsProbabilityMeasure μ := marginal_isProbability_of_law hP s
    let : IsMarkovKernel K := isMarkovKernel_twoLocusTransition (fun x => (hκ x).mem) t
    have hrow (a : Fin KB) (x : gameteSimplex KA KB) (hx : x ∈ F a) :
        |(K x).real E - (π a).real E| ≤ (1 / 2 : ℝ) ^ n := by
      exact ((hπ a).fixedBFace_geometric_marginals (hκ x) hθA hρ hπA0 hπA a (hπF a)
        ((ae_dirac_iff (hF a).measurableSet).2 hx)).1 n t ht E
    have h := finite_face_mixture_event_discrepancy F (fun i => (hF i).measurableSet) hdisj K μ
      π (fun i => (hπ i).isStationaryLaw.1) w hweights.1 (hweights.2 s) (by positivity) E hE hrow
    have hl := hP.time_mul_unfixedB_mass_le_of_zero_mutation κ hκ hπA d hd s
    rw [← marginal_compl_eq_unfixed_event hP F hF s] at hl
    have hLeak : μ.real (⋃ a, F a)ᶜ ≤ (KB : ℝ) * 2 ^ (d + 2) / (s : ℝ) :=
      measure_real_off_le_of_time_mul hs hl
    change |(twoLocusMarginal P (s + t)).real E - (∑ a, w a • π a).real E| ≤ _
    rw [← hP.marginal_transition κ hκ s t]
    exact h.trans (by linarith only [hLeak])
  refine ⟨π, (fun a => ⟨⟨Q a, hπ a⟩, hπF a⟩), hweights.1, hstat, hBound, ?_⟩
  obtain ⟨d, hd⟩ := exists_nat_ge (2 * |σ|)
  have hd' : |σ| ≤ (d + 1 : ℝ) / 2 := by linarith
  apply eventTV_tendsto_zero_of_split_bound _ _ (twoLocusSelectedMinorizationLag θA 1 σ)
    (2 * ((KB : ℝ) * 2 ^ (d + 2)))
  intro s t n hs ht E hE
  simpa only [mul_div_assoc] using hBound d hd' s t n hs ht E hE

end Rhone.Coalescent
