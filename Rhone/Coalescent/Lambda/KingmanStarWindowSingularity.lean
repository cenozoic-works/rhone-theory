/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.Lambda.KingmanStarGlobalTV
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
public import Mathlib.MeasureTheory.Measure.MutuallySingular

/-! # Mutual singularity from maximal event total variation -/

@[expose] public section

namespace Rhone.Probability

open Filter MeasureTheory
open scoped ENNReal

theorem mutuallySingular_of_eventTV_eq_one {Ω : Type*} [MeasurableSpace Ω]
    (M N : Measure Ω) [IsProbabilityMeasure M] [IsProbabilityMeasure N]
    (h : eventTV M N = 1) : M ⟂ₘ N := by
  have hApprox (d : ℝ) (hd : 0 < d) (hd' : d ≤ 1) :
      ∃ E : Set Ω, MeasurableSet E ∧ M Eᶜ ≤ ENNReal.ofReal d ∧ N E ≤ ENNReal.ofReal d := by
    have hlt : ENNReal.ofReal (1 - d) < eventTV M N := by
      rw [h, ← ENNReal.ofReal_one]
      exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0 : ℝ) < 1)).2 (by linarith)
    obtain ⟨E, hE, hab⟩ := lt_iSup_iff.1 hlt |>.imp fun E hE => lt_iSup_iff.1 hE
    have hAbs : 1 - d < |M.real E - N.real E| :=
      (ENNReal.ofReal_lt_ofReal_iff'.1 hab).1
    have hbound (U : Measure Ω) [IsProbabilityMeasure U] (E : Set Ω) : U.real E ≤ 1 :=
      (ENNReal.toReal_mono ENNReal.one_ne_top (prob_le_one : U E ≤ 1)).trans_eq ENNReal.toReal_one
    have hsumM := measureReal_add_measureReal_compl (μ := M) hE
    have hsumN := measureReal_add_measureReal_compl (μ := N) hE
    rw [probReal_univ] at hsumM hsumN
    have hOrient (S : Set Ω) (hS : MeasurableSet S) (hs : 1 - d < M.real S - N.real S) :
        M Sᶜ ≤ ENNReal.ofReal d ∧ N S ≤ ENNReal.ofReal d := by
      have hsum := measureReal_add_measureReal_compl (μ := M) hS
      rw [probReal_univ] at hsum
      have hM : M.real Sᶜ ≤ d := by linarith [measureReal_nonneg (μ := N) (s := S)]
      have hN : N.real S ≤ d := by linarith [hbound M S]
      rw [← ofReal_measureReal (measure_ne_top M Sᶜ), ← ofReal_measureReal (measure_ne_top N S)]
      exact ⟨ENNReal.ofReal_le_ofReal hM, ENNReal.ofReal_le_ofReal hN⟩
    by_cases hle : 0 ≤ M.real E - N.real E
    · rw [abs_of_nonneg hle] at hAbs
      exact ⟨E, hE, hOrient E hE hAbs⟩
    · rw [abs_of_nonpos (le_of_not_ge hle)] at hAbs
      exact ⟨Eᶜ, hE.compl, hOrient Eᶜ hE.compl (by linarith)⟩
  let d (k : ℕ) : ℝ := (1 / 2) ^ k
  choose E hE hM hN using fun k : ℕ =>
    hApprox (d k) (pow_pos (by norm_num) _) (pow_le_one₀ (by norm_num) (by norm_num))
  have hd : (∑' k, ENNReal.ofReal (d k)) ≠ ∞ :=
    (summable_geometric_of_lt_one (r := 1 / 2) (by norm_num) (by norm_num)).tsum_ofReal_ne_top
  have hMf : (∑' k, M (E k)ᶜ) ≠ ∞ := ne_top_of_le_ne_top hd (ENNReal.tsum_le_tsum hM)
  have hNf : (∑' k, N (E k)) ≠ ∞ := ne_top_of_le_ne_top hd (ENNReal.tsum_le_tsum hN)
  let F := {x | ∀ᶠ k in atTop, x ∉ E k}
  have hF : MeasurableSet F := by
    unfold F
    simp_rw [eventually_atTop]
    rw [Set.ofPred_exists]
    apply MeasurableSet.iUnion
    intro n
    rw [Set.ofPred_forall]
    apply MeasurableSet.iInter
    intro k
    by_cases h : n ≤ k
    · convert (hE k).compl using 1
      ext x
      simp [h]
    · simp [h]
  refine ⟨F, hF, ?_, ?_⟩
  · rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [ae_eventually_notMem (μ := M) hMf] with x hx hF
    have hh : ∀ᶠ k : ℕ in atTop, x ∉ E k := hF
    obtain ⟨k, hk, hn⟩ := (hx.and hh).exists
    exact hk hn
  · rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [ae_eventually_notMem (μ := N) hNf] with x hx
    exact fun hn => hn hx

end Rhone.Probability

namespace Rhone.Coalescent.ExchangeablePartition

open MeasureTheory Rhone.Probability
open scoped NNReal

theorem kingmanStarXi_populationWindow_mutuallySingular [∀ n, MetricSpace (XiPrefixState n)]
    (c e : ℝ≥0) (hc : 0 < (c : ℝ)) (he : 0 < (e : ℝ)) (T : ℝ≥0) (hT : 0 < T) :
    xiPopulationWindowLaw (kingmanStarXi (c + e) 0) T ⟂ₘ
      xiPopulationWindowLaw (kingmanStarXi c e) T :=
  mutuallySingular_of_eventTV_eq_one _ _
    (kingmanStarXi_populationWindow_eventTV_eq_one c e hc he T hT)

end Rhone.Coalescent.ExchangeablePartition
