/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as stated in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.FullARGPairTimeMoments
public import Rhone.Coalescent.FullARGMrcaPath
public import Rhone.Probability.FiniteLaws.FinitePoissonMixtureLimit

/-!
# Pairwise differences on a calendar-changed neutral recombining ARG

Source: hudson1983, p. 188, eq. (10), p. 189; tajima1989, p. 585, eq. (6)–(7). -/

@[expose] public section

namespace Rhone.Statistics.CalendarARGPairwise
open Coalescent Coalescent.IntervalProcess MeasureTheory ProbabilityTheory
open Rhone.Probability
open scoped ENNReal NNReal

noncomputable def elapsed (t : ℝ) : ℝ := (t + min t 1) / 2

theorem elapsed_measurable : Measurable elapsed :=
  (measurable_id.add (measurable_id.min measurable_const)).div_const _

theorem elapsed_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ elapsed t := by
  unfold elapsed
  exact div_nonneg (add_nonneg ht (le_min ht zero_le_one)) (by norm_num)

theorem elapsed_le (t : ℝ) : elapsed t ≤ t := by
  have ht := min_le_left t (1 : ℝ)
  unfold elapsed
  linarith

theorem elapsed_lt {t : ℝ} (ht : 1 < t) : elapsed t < t := by
  unfold elapsed
  rw [min_eq_right ht.le]
  linarith

theorem elapsed_early {t : ℝ} (ht : t ≤ 1) : elapsed t = t := by
  unfold elapsed
  rw [min_eq_left ht]
  ring

theorem elapsed_late {t : ℝ} (ht : 1 ≤ t) : elapsed t = (t + 1) / 2 := by
  simp [elapsed, min_eq_right ht]

theorem elapsed_mono : Monotone elapsed := by
  intro a b h
  unfold elapsed
  have hmin : min a (1 : ℝ) ≤ min b 1 := min_le_min h le_rfl
  linarith

noncomputable def operational (t : ℝ) : ℝ := if t ≤ 1 then t else 2 * t - 1

theorem operational_elapsed (t : ℝ) : operational (elapsed t) = t := by
  by_cases h : t ≤ 1
  · rw [elapsed_early h]
    simp [operational, h]
  · have ht : 1 < t := lt_of_not_ge h
    rw [elapsed_late ht.le]
    have hn : ¬(t + 1) / 2 ≤ 1 := by linarith
    rw [operational, ite_eq_right hn]
    ring

theorem elapsed_operational (t : ℝ) : elapsed (operational t) = t := by
  by_cases h : t ≤ 1
  · rw [operational, ite_eq_left h, elapsed_early h]
  · rw [operational, ite_eq_right h, elapsed_late (by linarith [lt_of_not_ge h])]
    ring

noncomputable def calendarEventPath (ω : EventPath) : EventPath :=
  fun k => (atTime (elapsed (ω k).1.1) (ω k).1,
    (elapsed (ω k).2.1, (ω k).2.2))

theorem ancestorLabel_calendarEventPath (N : ℕ) (ω : EventPath)
    (q : GenomicProbe) (i : Fin N) (k : ℕ) :
    ancestorLabel N (calendarEventPath ω) q i k = ancestorLabel N ω q i k := by
  induction k with
  | zero => rfl
  | succ k ih =>
      unfold ancestorLabel
      rw [ih]
      rfl

theorem calendarEventPath_genealogy
    {N : ℕ} {ω : EventPath} (hω : ChronologicalAncestryPath N ω)
    (q : GenomicProbe) (i j : Fin N)
    (he : ∃ k, ancestorLabel N ω q i k = ancestorLabel N ω q j k) :
    genealogyObservation N (calendarEventPath ω) q i j =
      ENNReal.ofReal (elapsed (genealogyObservation N ω q i j).toReal) := by
  classical
  let K := Nat.find he
  have hK : ancestorLabel N ω q i K = ancestorLabel N ω q j K := Nat.find_spec he
  have hfirst (f : ℝ → ℝ) (hf : Monotone f) :
      (⨅ k : ℕ, if ancestorLabel N ω q i k = ancestorLabel N ω q j k
        then ENNReal.ofReal (f (ω k).1.1) else ⊤) = ENNReal.ofReal (f (ω K).1.1) := by
    apply le_antisymm
    · simpa only [ite_eq_left hK] using (iInf_le (fun k : ℕ =>
        if ancestorLabel N ω q i k = ancestorLabel N ω q j k
        then ENNReal.ofReal (f (ω k).1.1) else ⊤) K)
    · apply le_iInf
      intro k
      by_cases h : ancestorLabel N ω q i k = ancestorLabel N ω q j k
      · rw [ite_eq_left h]
        exact ENNReal.ofReal_le_ofReal (hf (hω.time_monotone (Nat.find_min' he h)))
      · simp [h]
  unfold genealogyObservation
  simp_rw [ancestorLabel_calendarEventPath]
  change (⨅ k : ℕ, if ancestorLabel N ω q i k = ancestorLabel N ω q j k then
    ENNReal.ofReal (elapsed (ω k).1.1) else ⊤) =
    ENNReal.ofReal (elapsed (((⨅ k : ℕ, if ancestorLabel N ω q i k =
      ancestorLabel N ω q j k then ENNReal.ofReal (id (ω k).1.1) else ⊤) : ℝ≥0∞).toReal))
  rw [hfirst elapsed elapsed_mono, hfirst id monotone_id]
  simp only [id_eq, ENNReal.toReal_ofReal (hω.valid K).1]

theorem calendarEventPath_genealogy_ae (N : ℕ) (R : ℝ) (hR : 0 ≤ R) :
    ∀ᵐ ω ∂(eventProcess false R).pathLaw (initialState N, (0, .inl ())),
      ∀ q i j, genealogyObservation N (calendarEventPath ω) q i j =
        ENNReal.ofReal (elapsed (genealogyObservation N ω q i j).toReal) := by
  filter_upwards [eventProcess_chronologicalAncestryPath N false R,
    eventProcess_liveCount_reaches_one N R hR] with ω hω hterm
  obtain ⟨K, hK⟩ := hterm
  intro q i j
  have hc := (materialCount_le (fun a => materialContains a (q.val : ℝ)) (ω K).1).trans
    (hK K le_rfl)
  exact calendarEventPath_genealogy hω q i j
    ⟨K, ancestorLabel_eq_of_carrierCount_le_one hω q K hc i j⟩

theorem pairTime_calendar_ae_integrable (R : ℝ) (hR : 0 ≤ R) (q : GenomicProbe) :
    Integrable (fun g => elapsed (g q 0 1).toReal) (fullARGGenealogyLaw 2 R) ∧
      (∫ g, elapsed (g q 0 1).toReal ∂fullARGGenealogyLaw 2 R) < 1 := by
  let μ := fullARGGenealogyLaw 2 R
  let T : Genealogy 2 → ℝ≥0∞ := fun g => g q 0 1
  let C : Genealogy 2 → ℝ≥0∞ := fun g => ENNReal.ofReal (elapsed (T g).toReal)
  have hTm : Measurable T := measurable_pairTime q
  have hCm : Measurable C := ENNReal.measurable_ofReal.comp
    (elapsed_measurable.comp hTm.ennreal_toReal)
  have hT : (∫⁻ g, T g ∂μ) = 1 := fullARG_two_sample_pairTime_lintegral R hR q
  have hT₂ : (∫⁻ g, T g ^ 2 ∂μ) = 2 := fullARG_two_sample_pairTime_sq_lintegral R hR q
  have hTf : (∫⁻ g, T g ∂μ) < ⊤ := hT ▸ ENNReal.one_lt_top
  have hfin := ae_lt_top hTm hTf.ne
  have hle (g : Genealogy 2) : C g ≤ T g :=
    (ENNReal.ofReal_le_ofReal (elapsed_le _)).trans ENNReal.ofReal_toReal_le
  have hlt : ∃ᶠ g in ae μ, C g < T g := by
    by_contra! he
    have hbound : ∀ᵐ g ∂μ, T g ≤ 1 := by
      filter_upwards [he, hfin] with g hg hgf
      by_contra! hh
      have hhr : 1 < (T g).toReal :=
        (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hgf.ne).mpr hh
      exact not_lt_of_ge hg (by
        change ENNReal.ofReal (elapsed (T g).toReal) < T g
        conv_rhs => rw [← ENNReal.ofReal_toReal hgf.ne]
        exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (elapsed_lt hhr))
    have hsq : (∫⁻ g, T g ^ 2 ∂μ) ≤ ∫⁻ g, T g ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [hbound] with g hg
      rw [pow_two]
      calc
        T g * T g ≤ T g * 1 := by gcongr
        _ = T g := mul_one _
    rw [hT₂, hT] at hsq
    exact (by norm_num : ¬(2 : ℝ≥0∞) ≤ 1) hsq
  have hcf : (∫⁻ g, C g ∂μ) ≠ ⊤ := ne_of_lt ((lintegral_mono hle).trans_lt hTf)
  have hstrict : (∫⁻ g, C g ∂μ) < 1 := by
    rw [← hT]
    exact lintegral_strict_mono_of_ae_le_of_frequently_ae_lt hTm.aemeasurable hcf
      (Filter.Eventually.of_forall hle) (hlt.mono fun _ h => h.ne)
  have hreal (g : Genealogy 2) : (C g).toReal = elapsed (T g).toReal :=
    ENNReal.toReal_ofReal (elapsed_nonneg ENNReal.toReal_nonneg)
  refine ⟨(integrable_toReal_of_lintegral_ne_top hCm.aemeasurable hcf).congr
    (Filter.Eventually.of_forall hreal), ?_⟩
  change (∫ g, elapsed (T g).toReal ∂μ) < 1
  simp_rw [← hreal]
  rw [integral_toReal hCm.aemeasurable (ae_lt_top hCm hcf)]
  exact (ENNReal.toReal_lt_toReal hcf ENNReal.one_ne_top).mpr hstrict

abbrev MarkerBranches := Fin 2 × Fin 2

noncomputable def calendarTwoMarkerKernel (q : Fin 2 → GenomicProbe) :
    Kernel (Genealogy 2) (MarkerBranches → ℕ) :=
  (finitePoissonCountKernel (ι := MarkerBranches) (1 / 4)).comap
    (fun g p => elapsed (g (q p.1) 0 1).toReal)
    (measurable_pi_iff.mpr fun p =>
      elapsed_measurable.comp (measurable_pairTime (q p.1)).ennreal_toReal)

instance (q : Fin 2 → GenomicProbe) : IsMarkovKernel (calendarTwoMarkerKernel q) := by
  unfold calendarTwoMarkerKernel
  infer_instance

noncomputable def calendarTwoMarkerLaw (q : Fin 2 → GenomicProbe) :
    Measure (Genealogy 2 × (MarkerBranches → ℕ)) :=
  fullARGGenealogyLaw 2 1 ⊗ₘ calendarTwoMarkerKernel q

abbrev Site (counts : MarkerBranches → ℕ) := (b : MarkerBranches) × Fin (counts b)

def derivedAllele {counts : MarkerBranches → ℕ} (tip : Fin 2) (site : Site counts) : Bool :=
  decide (tip = site.1.2)

noncomputable def pairwiseDifferences (counts : MarkerBranches → ℕ) : ℝ :=
  ∑ b : MarkerBranches, (counts b : ℝ)

theorem pairwiseDifferences_eq_hamming (counts : MarkerBranches → ℕ) :
    pairwiseDifferences counts =
      ∑ site : Site counts, if derivedAllele 0 site = derivedAllele 1 site then 0 else 1 := by
  classical
  rw [Fintype.sum_sigma]
  unfold pairwiseDifferences
  apply Finset.sum_congr rfl
  intro b _
  obtain ⟨l,i⟩ := b
  fin_cases i <;> simp [derivedAllele]

theorem mean_calendarTwoMarkerPairwise_lt_unit (q : Fin 2 → GenomicProbe) :
    (∫ z, pairwiseDifferences z.2 ∂calendarTwoMarkerLaw q) < 1 := by
  let μ := fullARGGenealogyLaw 2 1
  let K := calendarTwoMarkerKernel q
  let T (g : Genealogy 2) (l : Fin 2) := elapsed (g (q l) 0 1).toReal
  have hiT (l : Fin 2) : Integrable (fun g => T g l) μ :=
    (pairTime_calendar_ae_integrable 1 (by norm_num) (q l)).1
  have hbound (l : Fin 2) : (∫ g, T g l ∂μ) < 1 :=
    (pairTime_calendar_ae_integrable 1 (by norm_num) (q l)).2
  let rate (g : Genealogy 2) (b : MarkerBranches) : ℝ≥0 :=
    (1 / 4) * Real.toNNReal (T g b.1)
  have hnon (counts : MarkerBranches → ℕ) : 0 ≤ pairwiseDifferences counts :=
    Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hk (g : Genealogy 2) : K g = Measure.pi (fun b => poissonMeasure (rate g b)) := rfl
  have hw : pairwiseDifferences = fun counts => ∑ b : MarkerBranches, (1 : ℝ) * (counts b : ℝ) :=
    funext fun _ => by simp [pairwiseDifferences]
  have hmean (g : Genealogy 2) :
      (∫ counts, pairwiseDifferences counts ∂K g) = 1 / 2 * (T g 0 + T g 1) := by
    rw [hk, hw, pi_poisson_integral_weighted_count]
    have hpos (b : MarkerBranches) : 0 ≤ T g b.1 := elapsed_nonneg ENNReal.toReal_nonneg
    simp only [one_mul, rate, NNReal.coe_mul, NNReal.coe_div, NNReal.coe_one,
      NNReal.coe_ofNat, Real.coe_toNNReal _ (hpos _), Fintype.sum_prod_type, Fin.sum_univ_two]
    ring
  have hobs : Measurable (fun z : Genealogy 2 × (MarkerBranches → ℕ) =>
      pairwiseDifferences z.2) :=
    (Measurable.of_discrete (f := pairwiseDifferences)).comp measurable_snd
  have hi : Integrable (fun z => pairwiseDifferences z.2) (μ ⊗ₘ K) := by
    apply (Measure.integrable_compProd_iff hobs.aestronglyMeasurable).mpr
    refine ⟨Filter.Eventually.of_forall fun g => ?_, ?_⟩
    · rw [hk, hw]
      exact pi_poisson_integrable_weighted_count (rate g) (fun _ => 1)
    · simp_rw [Real.norm_of_nonneg (hnon _), hmean]
      exact ((hiT 0).add (hiT 1)).const_mul _
  change (∫ z, pairwiseDifferences z.2 ∂(μ ⊗ₘ K)) < _
  rw [Measure.integral_compProd hi]
  simp only [hmean]
  rw [integral_const_mul, integral_add (hiT 0) (hiT 1)]
  linarith [hbound 0, hbound 1]

def exampleProbe (l : Fin 2) : GenomicProbe :=
  if l = 0 then ⟨0, by norm_num⟩ else ⟨1 / 2, by norm_num⟩

theorem distinct_marker_calendar_counterexample :
    exampleProbe 0 ≠ exampleProbe 1 ∧
      (∫ z, pairwiseDifferences z.2 ∂calendarTwoMarkerLaw exampleProbe) < 1 := by
  refine ⟨?_, mean_calendarTwoMarkerPairwise_lt_unit exampleProbe⟩
  intro h
  have h' := congrArg Subtype.val h
  norm_num [exampleProbe] at h'

end Rhone.Statistics.CalendarARGPairwise
