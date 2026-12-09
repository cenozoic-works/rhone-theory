/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module
public import Rhone.Coalescent.ARG.SampledPair
public import Rhone.Statistics.SiteFrequencySpectrum.MarkedPartitionPairwise

/-!
# Pairwise differences under linked finite-locus infinite-sites marks

Source: hudson1983, p. 188, eq. (10), p. 189; tajima1989, p. 585, eq. (6)–(7). -/

@[expose] public section

namespace Rhone.Statistics.FullARGMarkedPairwise
open MeasureTheory ProbabilityTheory Finset Coalescent Coalescent.IntervalProcess
open Rhone.Probability MarkedPartitionPairwise
open scoped ENNReal NNReal

noncomputable def locusClade {n : ℕ} (p : EventPath) (q : GenomicProbe) (k : ℕ)
    (i : Fin n) : Branch n :=
  univ.filter fun j => ancestorLabel n p q j k = ancestorLabel n p q i k

theorem mem_locusClade {n : ℕ} (p : EventPath) (q : GenomicProbe) (k : ℕ)
    (i j : Fin n) : i ∈ locusClade p q k j ↔
      ancestorLabel n p q i k = ancestorLabel n p q j k := by
  classical
  simp [locusClade]

noncomputable def locusCladeHold {n : ℕ} (p : EventPath) (q : GenomicProbe) (k : ℕ)
    (B : Branch n) : ℝ≥0∞ :=
  if B ≠ univ ∧ ∃ i : Fin n, locusClade p q k i = B then
    ENNReal.ofReal ((p (k + 1)).1.1 - (p k).1.1) else 0

noncomputable def locusCladeExposure {n : ℕ} (p : EventPath) (q : GenomicProbe)
    (B : Branch n) : ℝ≥0∞ := ∑' k, locusCladeHold p q k B

theorem measurable_locusClade {n : ℕ} (q : GenomicProbe) (k : ℕ) (i : Fin n) :
    Measurable fun p : EventPath => locusClade p q k i := by
  classical
  apply measurable_to_countable'
  intro B
  have h : {p : EventPath | locusClade p q k i = B} =
      ⋂ j : Fin n, {p : EventPath | (j ∈ locusClade p q k i) = (j ∈ B)} := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    exact ⟨fun he j => by rw [he], fun he => Finset.ext (fun j => iff_of_eq (he j))⟩
  change MeasurableSet {p : EventPath | locusClade p q k i = B}
  rw [h]
  apply MeasurableSet.iInter
  intro j
  simp only [mem_locusClade]
  exact measurableSet_eq_fun
    (measurableSet_setOfPred.mp (measurableSet_eq_fun (ancestorLabel_measurable n q j k)
      (ancestorLabel_measurable n q i k))) measurable_const

theorem measurable_locusCladeExposure {n : ℕ} (q : GenomicProbe) (B : Branch n) :
    Measurable fun p : EventPath => locusCladeExposure p q B := by
  unfold locusCladeExposure
  refine Measurable.tsum fun k => ?_
  unfold locusCladeHold
  apply Measurable.ite
  · refine MeasurableSet.inter ?_ ?_
    · exact MeasurableSet.const _
    · have h : {p : EventPath | ∃ i : Fin n, locusClade p q k i = B} =
          ⋃ i : Fin n, {p : EventPath | locusClade p q k i = B} := by
        ext p
        simp
      change MeasurableSet {p : EventPath | ∃ i : Fin n, locusClade p q k i = B}
      rw [h]
      exact MeasurableSet.iUnion fun i =>
        measurableSet_eq_fun (measurable_locusClade q k i) measurable_const
  · exact ENNReal.measurable_ofReal.comp
      (((measurable_pi_apply (k + 1)).fst.fst).sub ((measurable_pi_apply k).fst.fst))
  · exact measurable_const

theorem sum_pairWeight_locusCladeHold {n : ℕ} (p : EventPath) (q : GenomicProbe)
    (k : ℕ) (e : Fin 2 ↪ Fin n) :
    (∑ B : Branch n, ENNReal.ofReal (pairWeight e B) * locusCladeHold p q k B) =
      2 * sampledPairHoldAt p q (e 0) (e 1) k := by
  classical
  let A := locusClade p q k (e 0)
  let C := locusClade p q k (e 1)
  let d := ENNReal.ofReal ((p (k + 1)).1.1 - (p k).1.1)
  have href (i : Fin n) : i ∈ locusClade p q k i := (mem_locusClade _ _ _ _ _).mpr rfl
  have hmem (B : Branch n) (hB : ∃ i : Fin n, locusClade p q k i = B) (i : Fin n) :
      i ∈ B ↔ locusClade p q k i = B := by
    obtain ⟨j, rfl⟩ := hB
    refine ⟨fun hi => ?_, fun hi => hi ▸ href i⟩
    have hh := (mem_locusClade _ _ _ _ _).mp hi
    ext l
    simp only [mem_locusClade, hh]
  by_cases he : ancestorLabel n p q (e 0) k = ancestorLabel n p q (e 1) k
  · rw [sampledPairHoldAt, ite_eq_left he, mul_zero]
    apply Finset.sum_eq_zero
    intro B _
    by_cases hB : ∃ i : Fin n, locusClade p q k i = B
    · obtain ⟨i, rfl⟩ := hB
      simp [pairWeight, derivedAt, mem_locusClade, he]
    · simp [locusCladeHold, hB]
  · have he' : ancestorLabel n p q (e 1) k ≠ ancestorLabel n p q (e 0) k :=
      fun h => he h.symm
    have hAC : A ≠ C := by
      intro h
      apply he
      apply (mem_locusClade _ _ _ _ _).mp
      change e 0 ∈ C
      rw [← h]
      exact href (e 0)
    have hA : A ≠ univ := by
      intro h
      apply he'
      apply (mem_locusClade _ _ _ _ _).mp
      change e 1 ∈ A
      rw [h]
      exact mem_univ _
    have hC : C ≠ univ := by
      intro h
      apply he
      apply (mem_locusClade _ _ _ _ _).mp
      change e 0 ∈ C
      rw [h]
      exact mem_univ _
    rw [sampledPairHoldAt, ite_eq_right he]
    calc
      _ = ∑ B : Branch n, ((if B = A then d else 0) + (if B = C then d else 0)) := by
        apply sum_congr rfl
        intro B _
        by_cases hB : ∃ i : Fin n, locusClade p q k i = B
        · by_cases h₁ : B = A
          · subst B
            simp [pairWeight, derivedAt, locusCladeHold, hA, A, C, d,
              mem_locusClade, he', hAC]
          · by_cases h₂ : B = C
            · subst B
              simp [pairWeight, derivedAt, locusCladeHold, hC, A, C, d,
                mem_locusClade, he, hAC.symm]
            · have hx : locusClade p q k (e 0) ≠ B := Ne.symm h₁
              have hy : locusClade p q k (e 1) ≠ B := Ne.symm h₂
              simp [pairWeight, derivedAt, hmem B hB, h₁, h₂, hx, hy]
        · have hx : B ≠ A := fun h => hB ⟨e 0, h.symm⟩
          have hy : B ≠ C := fun h => hB ⟨e 1, h.symm⟩
          simp [locusCladeHold, hB, hx, hy]
      _ = 2 * d := by rw [sum_add_distrib, two_mul]; simp

theorem sum_pairWeight_locusCladeExposure {n : ℕ} (p : EventPath) (q : GenomicProbe)
    (e : Fin 2 ↪ Fin n) :
    (∑ B : Branch n, ENNReal.ofReal (pairWeight e B) * locusCladeExposure p q B) =
      2 * ∑' k, sampledPairHoldAt p q (e 0) (e 1) k := by
  classical
  unfold locusCladeExposure
  simp_rw [← ENNReal.tsum_mul_left]
  let f (B : Branch n) (k : ℕ) :=
    ENNReal.ofReal (pairWeight e B) * locusCladeHold p q k B
  calc
    (∑ B : Branch n, ∑' k : ℕ, f B k) = ∑' B : Branch n, ∑' k : ℕ, f B k :=
      (tsum_fintype (fun B : Branch n => ∑' k : ℕ, f B k)).symm
    _ = ∑' k : ℕ, ∑' B : Branch n, f B k := ENNReal.tsum_comm
    _ = _ := by
      apply tsum_congr
      intro k
      rw [tsum_fintype, sum_pairWeight_locusCladeHold]

noncomputable def markerPathLaw (n : ℕ) (R : ℝ) : Measure EventPath :=
  (eventProcess false R).pathLaw (initialState n, (0, .inl ()))

theorem locusCladeExposure_ae_lt_top (n : ℕ) (R : ℝ) (hR : 0 ≤ R) (q : GenomicProbe) :
    ∀ᵐ p ∂markerPathLaw n R, ∀ B : Branch n, locusCladeExposure p q B < ⊤ := by
  filter_upwards [eventProcess_chronologicalAncestryPath n false R,
    eventProcess_liveCount_reaches_one n R hR] with p hp ht
  obtain ⟨K, hK⟩ := ht
  intro B
  unfold locusCladeExposure
  rw [tsum_eq_sum (s := Finset.range K)]
  · apply ENNReal.sum_lt_top.mpr
    intro k _
    unfold locusCladeHold
    split_ifs <;> simp
  · intro k hk
    have hc := (materialCount_le (fun a => materialContains a (q.val : ℝ)) (p k).1).trans
      (hK k (by simpa using hk))
    have H (i : Fin n) : locusClade p q k i = univ := by
      apply eq_univ_of_forall
      intro j
      exact (mem_locusClade _ _ _ _ _).mpr
        (ancestorLabel_eq_of_carrierCount_le_one hp q k hc j i)
    unfold locusCladeHold
    apply ite_eq_right
    rintro ⟨hB,i,hBi⟩
    exact hB (hBi.symm.trans (H i))

variable {L : Type*} [Fintype L]

noncomputable def markerMutationKernel (n : ℕ) (q : L → GenomicProbe) (θ : L → ℝ≥0) :
    Kernel EventPath (L × Branch n → ℕ) :=
  (finitePoissonCountKernel (ι := L × Branch n) 1).comap (fun p s =>
    (θ s.1 : ℝ) / 2 * (locusCladeExposure p (q s.1) s.2).toReal)
    (measurable_pi_iff.mpr fun s =>
      (measurable_locusCladeExposure (q s.1) s.2).ennreal_toReal.const_mul _)

instance (n : ℕ) (q : L → GenomicProbe) (θ : L → ℝ≥0) :
    IsMarkovKernel (markerMutationKernel n q θ) := by
  unfold markerMutationKernel
  infer_instance

noncomputable def markedMarkerLaw (n : ℕ) (R : ℝ) (q : L → GenomicProbe) (θ : L → ℝ≥0) :
    Measure (EventPath × (L × Branch n → ℕ)) :=
  markerPathLaw n R ⊗ₘ markerMutationKernel n q θ

noncomputable def totalPairDifferences {n : ℕ} (e : Fin 2 ↪ Fin n) (marks : L × Branch n → ℕ) :
    ℝ := ∑ s : L × Branch n, pairWeight e s.2 * (marks s : ℝ)

abbrev MarkerSite {n : ℕ} (marks : L × Branch n → ℕ) := (s : L × Branch n) × Fin (marks s)

def markerDerivedAllele {n : ℕ} {marks : L × Branch n → ℕ}
    (tip : Fin n) (site : MarkerSite marks) : Bool :=
  derivedAt tip site.1.2

theorem totalPairDifferences_eq_siteSum {n : ℕ} (e : Fin 2 ↪ Fin n)
    (marks : L × Branch n → ℕ) :
    totalPairDifferences e marks = ∑ site : MarkerSite marks,
      if markerDerivedAllele (e 0) site ≠ markerDerivedAllele (e 1) site then 1 else 0 := by
  classical
  rw [Fintype.sum_sigma]
  unfold totalPairDifferences
  apply sum_congr rfl
  intro s _
  by_cases h : derivedAt (e 0) s.2 = derivedAt (e 1) s.2 <;>
    simp [markerDerivedAllele, pairWeight, h]

noncomputable def totalPairwiseMean {n : ℕ} (marks : L × Branch n → ℕ) : ℝ :=
  (∑ e : Fin 2 ↪ Fin n, totalPairDifferences e marks) / Fintype.card (Fin 2 ↪ Fin n)

theorem integrable_mean_totalPairDifferences {n : ℕ} (R : ℝ) (hR : 0 ≤ R)
    (q : L → GenomicProbe) (θ : L → ℝ≥0) (e : Fin 2 ↪ Fin n) :
    Integrable (fun z => totalPairDifferences e z.2) (markedMarkerLaw n R q θ) ∧
      (∫ z, totalPairDifferences e z.2 ∂markedMarkerLaw n R q θ) = ∑ l, (θ l : ℝ) := by
  classical
  let ρ := markerPathLaw n R
  have : IsProbabilityMeasure ρ := by
    dsimp [ρ, markerPathLaw]
    infer_instance
  let K := markerMutationKernel n q θ
  let T (p : EventPath) (l : L) := genealogyObservation n p (q l) (e 0) (e 1)
  have hT (l : L) : Measurable (fun p => T p l) :=
    (measurable_pi_apply (e 1)).comp ((measurable_pi_apply (e 0)).comp
      ((measurable_pi_apply (q l)).comp (genealogyObservation_measurable n)))
  have hE (l : L) : (∫⁻ p, T p l ∂ρ) = 1 := by
    have he : e 0 ≠ e 1 := fun h => by exact (by decide : (0 : Fin 2) ≠ 1) (e.injective h)
    have h := fullARG_sampledPair_time_lintegral n R hR (q l) he
    change (∫⁻ g : Genealogy n, g (q l) (e 0) (e 1) ∂ρ.map (genealogyObservation n)) = 1 at h
    rwa [lintegral_map ((measurable_pi_apply (e 1)).comp ((measurable_pi_apply (e 0)).comp
      (measurable_pi_apply (q l)))) (genealogyObservation_measurable n)] at h
  have hTfin (l : L) : (∫⁻ p, T p l ∂ρ) ≠ ⊤ := by rw [hE]; exact ENNReal.one_ne_top
  have hiT (l : L) : Integrable (fun p => (T p l).toReal) ρ :=
    integrable_toReal_of_lintegral_ne_top (hT l).aemeasurable (hTfin l)
  have hfin : ∀ᵐ p ∂ρ, ∀ l : L, ∀ B : Branch n, locusCladeExposure p (q l) B < ⊤ := by
    rw [ae_all_iff]
    exact fun l => locusCladeExposure_ae_lt_top n R hR (q l)
  have hsum : ∀ᵐ p ∂ρ, ∀ l : L,
      (∑ B : Branch n, ENNReal.ofReal (pairWeight e B) * locusCladeExposure p (q l) B) =
        2 * T p l := by
    rw [ae_all_iff]
    intro l
    filter_upwards [eventProcess_chronologicalAncestryPath n false R,
      eventProcess_liveCount_reaches_one n R hR] with p hp ht
    obtain ⟨j, hj⟩ := ht
    have hc := (materialCount_le (fun a => materialContains a ((q l).val : ℝ)) (p j).1).trans
      (hj j le_rfl)
    have hh : e 0 ≠ e 1 := fun h => (by decide : (0 : Fin 2) ≠ 1) (e.injective h)
    rw [sum_pairWeight_locusCladeExposure, (sampledPairEpochSum hp (q l) hh
      ⟨j, ancestorLabel_eq_of_carrierCount_le_one hp (q l) j hc _ _⟩).1]
  have hw (B : Branch n) : 0 ≤ pairWeight e B := by unfold pairWeight; split_ifs <;> norm_num
  let rates (p : EventPath) (s : L × Branch n) :=
    Real.toNNReal ((θ s.1 : ℝ) / 2 * (locusCladeExposure p (q s.1) s.2).toReal)
  have hmean : (fun p => ∫ marks, totalPairDifferences e marks ∂K p) =ᵐ[ρ]
      (fun p => ∑ l, (θ l : ℝ) * (T p l).toReal) := by
    filter_upwards [hfin, hsum] with p hp hs
    change (∫ marks, ∑ s : L × Branch n, pairWeight e s.2 * (marks s : ℝ)
      ∂Measure.pi (fun s => poissonMeasure (1 * rates p s))) = _
    simp only [one_mul]
    rw [pi_poisson_integral_weighted_count, Fintype.sum_prod_type]
    apply sum_congr rfl
    intro l _
    have ha := congrArg ENNReal.toReal (hs l)
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofNat, ENNReal.toReal_sum (fun B _ =>
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hp l B).ne)] at ha
    simp_rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hw _)] at ha
    have hrates (B : Branch n) : (rates p (l,B) : ℝ) =
        (θ l : ℝ) / 2 * (locusCladeExposure p (q l) B).toReal :=
      Real.coe_toNNReal _ (by positivity)
    simp_rw [hrates]
    simp_rw [show ∀ B : Branch n, pairWeight e B *
      ((θ l : ℝ) / 2 * (locusCladeExposure p (q l) B).toReal) =
      ((θ l : ℝ) / 2) * (pairWeight e B * (locusCladeExposure p (q l) B).toReal) by
        intro B; ring]
    rw [← mul_sum, ha]
    ring
  have hobs : Measurable (fun z : EventPath × (L × Branch n → ℕ) =>
      totalPairDifferences e z.2) := (Measurable.of_discrete (f := totalPairDifferences e)).comp measurable_snd
  have hi : Integrable (fun z => totalPairDifferences e z.2) (ρ ⊗ₘ K) := by
    apply (Measure.integrable_compProd_iff hobs.aestronglyMeasurable).mpr
    refine ⟨Filter.Eventually.of_forall fun p => ?_, ?_⟩
    · exact pi_poisson_integrable_weighted_count (fun s => 1 * rates p s) (fun s => pairWeight e s.2)
    · have hnon (marks : L × Branch n → ℕ) : 0 ≤ totalPairDifferences e marks :=
        sum_nonneg fun s _ => mul_nonneg (hw s.2) (Nat.cast_nonneg _)
      simp_rw [Real.norm_of_nonneg (hnon _)]
      exact (integrable_finsetSum _ (fun l _ => (hiT l).const_mul (θ l : ℝ))).congr hmean.symm
  refine ⟨hi, ?_⟩
  change (∫ z, totalPairDifferences e z.2 ∂(ρ ⊗ₘ K)) = _
  rw [Measure.integral_compProd hi, integral_congr_ae hmean, integral_finsetSum]
  · refine sum_congr rfl fun l _ => ?_
    rw [integral_const_mul, integral_toReal (hT l).aemeasurable (ae_lt_top (hT l) (hTfin l)),
      hE, ENNReal.toReal_one, mul_one]
  · exact fun l _ => (hiT l).const_mul _

theorem mean_totalPairwiseMean {n : ℕ} (hn : 2 ≤ n) (R : ℝ) (hR : 0 ≤ R)
    (q : L → GenomicProbe) (θ : L → ℝ≥0) :
    (∫ z, totalPairwiseMean z.2 ∂markedMarkerLaw n R q θ) = ∑ l, (θ l : ℝ) := by
  classical
  unfold totalPairwiseMean
  have hpair := fun e : Fin 2 ↪ Fin n => integrable_mean_totalPairDifferences R hR q θ e
  rw [integral_div, integral_finsetSum _ (fun e _ => (hpair e).1)]
  simp_rw [show ∀ e : Fin 2 ↪ Fin n,
    (∫ z, totalPairDifferences e z.2 ∂markedMarkerLaw n R q θ) = ∑ l, (θ l : ℝ) from
      fun e => (hpair e).2]
  have : Nonempty (Fin 2 ↪ Fin n) := ⟨Fin.castLEEmb hn⟩
  have hcard : (Fintype.card (Fin 2 ↪ Fin n) : ℝ) ≠ 0 := by positivity
  simp only [sum_const, card_univ, nsmul_eq_mul]
  field_simp

end Rhone.Statistics.FullARGMarkedPairwise
