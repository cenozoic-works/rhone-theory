/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Statistics.Identifiability.GenicSfs.SfsDownsampling
public import Rhone.Statistics.Identifiability.GenicSfs.FourSfsThreshold
public import Rhone.Statistics.SiteFrequencySpectrum.NeutralSfsSemigroup
public import Rhone.Statistics.SiteFrequencySpectrum.NeutralSfsDeletion
public import Rhone.Statistics.SelectionInference.HypergeometricComposition

/-! # The four-sample SFS separator is inherited by all larger samples -/

@[expose] public section

namespace Rhone.Statistics.Identifiability

open Coalescent MeasureTheory WrightFisherSampleInformation
open scoped NNReal

/-- Source: kingman1982, Thm 3; wakeley2009, sec. 3.2. -/
theorem variableSizeMarkedLaw_sfs_delete_one {ν : ℝ → ℝ} (hν : IsSizeFunction ν)
    (hI : IntegrableOn (fun t => Real.exp (-cumIntensity ν t)) (Set.Ioi 0))
    {n i : ℕ} (hi : 1 ≤ i) (hin : i < n) (θ : ℝ≥0) :
    ((n + 1 : ℕ) : ℝ) * (∫ x, markedKingmanSfs n i x ∂variableSizeMarkedLaw n ν θ) =
      ((n + 1 - i : ℕ) : ℝ) *
        (∫ x, markedKingmanSfs (n + 1) i x ∂variableSizeMarkedLaw (n + 1) ν θ) +
      ((i + 1 : ℕ) : ℝ) *
        (∫ x, markedKingmanSfs (n + 1) (i + 1) x ∂variableSizeMarkedLaw (n + 1) ν θ) := by
  have h₁ := integrableOn_kingmanSemigroupSfs_cumIntensity hν hI hi
    (show i < n + 1 by omega)
  have h₂ := integrableOn_kingmanSemigroupSfs_cumIntensity hν hI
    (show 1 ≤ i + 1 by omega) (show i + 1 < n + 1 by omega)
  have h := integral_kingmanSfsSemigroupReward_delete_one
    (volume.restrict (Set.Ioi 0)) (cumIntensity ν) (by omega : 0 < i) h₁ h₂
  rw [variableSizeMarkedLaw_sfs_mean_semigroup hν hI hi hin θ,
    variableSizeMarkedLaw_sfs_mean_semigroup hν hI hi (show i < n + 1 by omega) θ,
    variableSizeMarkedLaw_sfs_mean_semigroup hν hI
      (show 1 ≤ i + 1 by omega) (show i + 1 < n + 1 by omega) θ]
  dsimp only [kingmanSfsSemigroupReward] at h
  linear_combination ((θ : ℝ) / 2) * h

/-- Source: kingman1982, Thm 3. -/
theorem downsampleSpectrum_variableSizeMarkedLaw_delete_one {ν : ℝ → ℝ}
    (hν : IsSizeFunction ν)
    (hI : IntegrableOn (fun t => Real.exp (-cumIntensity ν t)) (Set.Ioi 0))
    {n : ℕ} (i : Fin (n + 1)) (hi : 0 < i.val) (hin : i.val < n) (θ : ℝ≥0) :
    downsampleSpectrum (Nat.le_succ n)
      (fun j => ∫ x, markedKingmanSfs (n + 1) j x ∂variableSizeMarkedLaw (n + 1) ν θ) i =
      ∫ x, markedKingmanSfs n i x ∂variableSizeMarkedLaw n ν θ := by
  apply (mul_left_cancel₀ (show ((n + 1 : ℕ) : ℝ) ≠ 0 by positivity))
  rw [downsampleSpectrum_delete_one _ i hin, variableSizeMarkedLaw_sfs_delete_one hν hI hi hin θ]

/-- Source: kingman1982, Thm 3. -/
theorem downsampleSpectrum_variableSizeMarkedLaw {ν : ℝ → ℝ}
    (hν : IsSizeFunction ν)
    (hI : IntegrableOn (fun t => Real.exp (-cumIntensity ν t)) (Set.Ioi 0))
    {m n : ℕ} (hm : m ≤ n) (i : Fin (m + 1)) (hi : 0 < i.val) (him : i.val < m)
    (θ : ℝ≥0) :
    downsampleSpectrum hm
      (fun j => ∫ x, markedKingmanSfs n j x ∂variableSizeMarkedLaw n ν θ) i =
      ∫ x, markedKingmanSfs m i x ∂variableSizeMarkedLaw m ν θ := by
  let p (N j : ℕ) := ∫ x, markedKingmanSfs N j x ∂variableSizeMarkedLaw N ν θ
  change downsampleSpectrum hm (p n) i = p m i
  induction hm with
  | refl =>
    unfold downsampleSpectrum
    simp only [hypergeometricObservation_refl, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ i)]
  | @step n hm ih =>
    change downsampleSpectrum (Nat.le_trans hm (Nat.le_succ n)) (p (n + 1)) i = p m i
    rw [← ih]
    unfold downsampleSpectrum
    simp_rw [← hypergeometricObservation_comp (n + 1) n m (Nat.le_succ n) hm]
    calc
      _ = ∑ k : Fin (n + 1), downsampleSpectrum (Nat.le_succ n) (p (n + 1)) k *
          (hypergeometricObservation n m hm k).mass i := by
        simp_rw [downsampleSpectrum, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro k _
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ = _ := by
        apply Finset.sum_congr rfl
        intro k _
        by_cases hk : 0 < k.val ∧ k.val < n
        · rw [downsampleSpectrum_variableSizeMarkedLaw_delete_one hν hI k hk.1 hk.2 θ]
        · rw [hypergeometricObservation_mass_zero_of_endpoint n m hm i hi him k hk,
            mul_zero, mul_zero]

/-- Source: kingman1982, Thm 3; sawyer_hartl1992, eq. (11)–(12). -/
theorem variableSizeMarkedLaw_genicPrf_match_delete_one {ν : ℝ → ℝ}
    (hν : IsSizeFunction ν)
    (hI : IntegrableOn (fun t => Real.exp (-cumIntensity ν t)) (Set.Ioi 0))
    (n : ℕ) (θ : ℝ≥0) (θs a : ℝ)
    (h : ∀ j, 0 < j → j < n + 1 →
      (∫ x, markedKingmanSfs (n + 1) j x ∂variableSizeMarkedLaw (n + 1) ν θ) =
        θs * genicPrfBin a (n + 1) j) :
    ∀ i, 0 < i → i < n →
      (∫ x, markedKingmanSfs n i x ∂variableSizeMarkedLaw n ν θ) = θs * genicPrfBin a n i := by
  intro i hi hin
  let k : Fin (n + 1) := ⟨i, by omega⟩
  have hkn : k.val < n := hin
  have hk0 : 0 < k.val := hi
  rw [← downsampleSpectrum_variableSizeMarkedLaw_delete_one hν hI k hk0 hkn θ,
    downsampleSpectrum_congr_internal (Nat.le_succ n) hk0 hkn h]
  unfold downsampleSpectrum
  simp_rw [mul_assoc, ← Finset.mul_sum]
  change θs * downsampleSpectrum (Nat.le_succ n) (genicPrfBin a (n + 1)) k = _
  rw [downsampleSpectrum_genicPrfBin a (Nat.le_succ n) hk0 hkn]

/-- Source: kingman1982, Thm 3; sawyer_hartl1992, eq. (11)–(12). -/
theorem variableSizeMarkedLaw_genicPrf_match_of_le {ν : ℝ → ℝ}
    (hν : IsSizeFunction ν)
    (hI : IntegrableOn (fun t => Real.exp (-cumIntensity ν t)) (Set.Ioi 0))
    {m n : ℕ} (hm : m ≤ n) (θ : ℝ≥0) (θs a : ℝ)
    (h : ∀ j, 0 < j → j < n →
      (∫ x, markedKingmanSfs n j x ∂variableSizeMarkedLaw n ν θ) = θs * genicPrfBin a n j) :
    ∀ i, 0 < i → i < m →
      (∫ x, markedKingmanSfs m i x ∂variableSizeMarkedLaw m ν θ) = θs * genicPrfBin a m i := by
  intro i hi him
  let k : Fin (m + 1) := ⟨i, by omega⟩
  have hk0 : 0 < k.val := hi
  have hkm : k.val < m := him
  rw [← downsampleSpectrum_variableSizeMarkedLaw hν hI hm k hk0 hkm θ,
    downsampleSpectrum_congr_internal hm hk0 hkm h]
  unfold downsampleSpectrum
  simp_rw [mul_assoc, ← Finset.mul_sum]
  change θs * downsampleSpectrum hm (genicPrfBin a n) k = _
  rw [downsampleSpectrum_genicPrfBin a hm hk0 hkm]

/-- Source: kingman1982, Thm 3; sawyer_hartl1992, eq. (11)–(12). -/
theorem genicPrf_separates_variableSizeMarkedLaw_of_four_contrast
    {n : ℕ} (hn : 4 ≤ n) {a : ℝ} (ha : genicPrfBin a 4 2 < genicPrfBin a 4 3)
    {ν : ℝ → ℝ} (hν : IsSizeFunction ν)
    (hI : IntegrableOn (fun t => Real.exp (-cumIntensity ν t)) (Set.Ioi 0))
    (θ : ℝ≥0) {θs : ℝ} (hθs : 0 < θs) :
    ¬ (∀ i, 0 < i → i < n →
      (∫ x, markedKingmanSfs n i x ∂variableSizeMarkedLaw n ν θ) = θs * genicPrfBin a n i) := by
  intro h
  have h₄ := variableSizeMarkedLaw_genicPrf_match_of_le hν hI hn θ θs a h
  have hneutral := variableSizeMarkedLaw_four_bin_three_le_two hν hI θ
  rw [h₄ 3 (by decide) (by decide), h₄ 2 (by decide) (by decide)] at hneutral
  exact (not_lt_of_ge hneutral) (mul_lt_mul_of_pos_left ha hθs)

/-- Source: kingman1982, Thm 3; sawyer_hartl1992, eq. (11)–(12). -/
theorem genicPrf_separates_variableSizeMarkedLaw_of_186_div_25
    {n : ℕ} (hn : 4 ≤ n) {a : ℝ} (ha : 186 / 25 ≤ a)
    {ν : ℝ → ℝ} (hν : IsSizeFunction ν)
    (hI : IntegrableOn (fun t => Real.exp (-cumIntensity ν t)) (Set.Ioi 0))
    (θ : ℝ≥0) {θs : ℝ} (hθs : 0 < θs) :
    ¬ (∀ i, 0 < i → i < n →
      (∫ x, markedKingmanSfs n i x ∂variableSizeMarkedLaw n ν θ) = θs * genicPrfBin a n i) :=
  genicPrf_separates_variableSizeMarkedLaw_of_four_contrast hn
    (genicPrf_four_bin_two_lt_three_of_186_div_25 ha) hν hI θ hθs

/-- Source: kingman1982, Thm 3; wakeley2009, sec. 3.2. -/
theorem genicPrf_separates_variableSizeMarkedLaw_of_four_weak_contrast
    {n : ℕ} (hn : 4 ≤ n) {a : ℝ} (ha : genicPrfBin a 4 2 ≤ genicPrfBin a 4 3)
    {ν : ℝ → ℝ} (hν : IsSizeFunction ν)
    (hI : IntegrableOn (fun t => Real.exp (-cumIntensity ν t)) (Set.Ioi 0))
    (θ : ℝ≥0) (hθ : 0 < (θ : ℝ)) {θs : ℝ} (hθs : 0 < θs) :
    ¬ (∀ i, 0 < i → i < n →
      (∫ x, markedKingmanSfs n i x ∂variableSizeMarkedLaw n ν θ) = θs * genicPrfBin a n i) := by
  intro h
  have h₄ := variableSizeMarkedLaw_genicPrf_match_of_le hν hI hn θ θs a h
  obtain ⟨_, _, _, _, _, _, hCB⟩ := neutral_four_clock_strict_moments hν hI
  obtain ⟨_, h₂, h₃⟩ := variableSizeMarkedLaw_four_bin_formulas hν hI θ
  rw [h₄ 2 (by decide) (by decide)] at h₂
  rw [h₄ 3 (by decide) (by decide)] at h₃
  have hp := mul_pos hθ (sub_pos.mpr hCB)
  have hs := mul_le_mul_of_nonneg_left ha hθs.le
  linarith

/-- Source: kingman1982, Thm 3; sawyer_hartl1992, eq. (11)–(12). -/
theorem genicPrf_four_crossing_separates_all_larger_samples :
    ∃ c : ℝ, (743381 / 100000 : ℝ) < c ∧ c < 371691 / 50000 ∧
      ∀ {n : ℕ} (_hn : 4 ≤ n) {a : ℝ} (_ha : c ≤ a)
        {ν : ℝ → ℝ} (_hν : IsSizeFunction ν)
        (_hI : IntegrableOn (fun t => Real.exp (-cumIntensity ν t)) (Set.Ioi 0))
        (θ : ℝ≥0) (_hθ : 0 < (θ : ℝ)) {θs : ℝ} (_hθs : 0 < θs),
        ¬ (∀ i, 0 < i → i < n →
          (∫ x, markedKingmanSfs n i x ∂variableSizeMarkedLaw n ν θ) = θs * genicPrfBin a n i) := by
  obtain ⟨c, h₁, h₂, heq, _, habove⟩ := genicPrf_four_upper_face_crossing
  refine ⟨c, h₁, h₂, ?_⟩
  intro n hn a ha ν hν hI θ hθ θs hθs
  apply genicPrf_separates_variableSizeMarkedLaw_of_four_weak_contrast hn _ hν hI θ hθ hθs
  rcases ha.eq_or_lt with rfl | h'
  · exact heq.le
  · exact (habove _ h').le

end Rhone.Statistics.Identifiability
