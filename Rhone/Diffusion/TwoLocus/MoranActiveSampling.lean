/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Diffusion.TwoLocus.MoranIIDConcentration

/-! # Active-support Moran sampling and finite-grid approximation -/

@[expose] public section

namespace Rhone.Diffusion

open MeasureTheory ProbabilityTheory Set Finset Filter Topology
open scoped ENNReal

variable {N KA KB : ℕ}

theorem moranSamplePopulation_mixed_match_lower_on
    (π : Measure (gameteSimplex KA KB)) [IsProbabilityMeasure π]
    (B : Set (Fin KA × Fin KB)) (S : Finset (Fin N)) (v : MoranPopulation N KA KB)
    (hv : ∀ j, v j ∈ B) {ε : ℝ} (hε : 0 ≤ ε) :
    ENNReal.ofReal (ε ^ S.card) * π {x | ∀ g ∈ B, ε ≤ x.val g} ≤
      (moranSamplePopulation N ∘ₘ π) (moranMatch S v) := by
  let E : Set (gameteSimplex KA KB) := {x | ∀ g ∈ B, ε ≤ x.val g}
  have hE : MeasurableSet E := by
    have he : E = ⋂ g : B, {x : gameteSimplex KA KB | ε ≤ x.val g.val} := by
      ext x
      simp [E]
    rw [he]
    exact MeasurableSet.iInter fun g => measurableSet_le measurable_const
      (((continuous_apply g.val).comp continuous_subtype_val).measurable)
  rw [Measure.bind_apply MeasurableSet.of_discrete (moranSamplePopulation N).aemeasurable]
  change ENNReal.ofReal (ε ^ S.card) * π E ≤ _
  rw [← setLIntegral_const, ← lintegral_indicator hE]
  apply lintegral_mono
  intro x
  change E.indicator (fun _ => ENNReal.ofReal (ε ^ S.card)) x ≤
    moranSamplePopulation N x (moranMatch S v)
  by_cases hx : x ∈ E
  · rw [indicator_of_mem hx, moranSamplePopulation_match]
    rw [ENNReal.ofReal_pow hε, ← Finset.prod_const]
    exact Finset.prod_le_prod fun j _ => ENNReal.ofReal_le_ofReal (hx (v j) (hv j))
  · rw [indicator_of_notMem hx]
    exact bot_le

theorem moranSamplePopulation_supported_on
    (x : gameteSimplex KA KB) (B : Set (Fin KA × Fin KB))
    (hB : ∀ g, g ∉ B → x.val g = 0) :
    ∀ᵐ v ∂moranSamplePopulation N x, ∀ j, v j ∈ B := by
  have hjg (j : Fin N) (g : Fin KA × Fin KB) :
      ∀ᵐ v ∂moranSamplePopulation N x, v j = g → g ∈ B := by
    by_cases hg : g ∈ B
    · exact Eventually.of_forall fun _ _ => hg
    · have hnull : moranSamplePopulation N x {v : MoranPopulation N KA KB | v j = g} = 0 := by
        have he : {v : MoranPopulation N KA KB | v j = g} = moranMatch {j} (fun _ => g) := by
          ext v
          simp [moranMatch]
        rw [he, moranSamplePopulation_match, Finset.prod_singleton, hB g hg, ENNReal.ofReal_zero]
      have hn : ∀ᵐ v ∂moranSamplePopulation N x, ¬ v j = g := by
        apply ae_iff.mpr
        simpa only [not_not] using hnull
      exact hn.mono fun v hv he => (hv he).elim
  have hAll := eventually_all.mpr (fun j => eventually_all.mpr (hjg j))
  exact hAll.mono fun v hv j => hv j (v j) rfl

theorem exists_moranFreq_tendsto_supported_on
    (M : ℕ → ℕ) (hM0 : ∀ n, 0 < M n) (hM : Tendsto M atTop atTop)
    (x : gameteSimplex KA KB) (B : Set (Fin KA × Fin KB))
    (hB : ∀ g, g ∉ B → x.val g = 0) :
    ∃ v : ∀ n, MoranPopulation (M n) KA KB,
      (∀ n j, v n j ∈ B) ∧
        Tendsto (fun n => moranFreq (M n) (v n)) atTop (𝓝 x.val) := by
  classical
  have hChoose (n : ℕ) : ∃ v : MoranPopulation (M n) KA KB,
      (∀ j, v j ∈ B) ∧ dist (moranFreq (M n) v) x.val ^ 2 ≤ (KA : ℝ) * KB / (M n : ℝ) := by
    let P := moranSamplePopulation (M n) x
    let f (v : MoranPopulation (M n) KA KB) := dist (moranFreq (M n) v) x.val ^ 2
    let good : Finset (MoranPopulation (M n) KA KB) := Finset.univ.filter (fun v => ∀ j, v j ∈ B)
    have hae : ∀ᵐ v ∂P, ∀ j, v j ∈ B := moranSamplePopulation_supported_on x B hB
    obtain ⟨v₀, hv₀⟩ := hae.exists
    have hg : good.Nonempty := ⟨v₀, mem_filter.mpr ⟨mem_univ _, hv₀⟩⟩
    obtain ⟨v, hv, hmin⟩ := exists_min_image good f hg
    refine ⟨v, (mem_filter.mp hv).2, ?_⟩
    have hle : f v ≤ ∫ w, f w ∂P := by
      simpa only [integral_const, probReal_univ, one_smul] using
        integral_mono_ae (integrable_const (f v)) (Integrable.of_finite (f := f) (μ := P))
          (hae.mono fun w hw => hmin w (mem_filter.mpr ⟨mem_univ _, hw⟩))
    exact hle.trans (moranSamplePopulation_freq_dist_sq_le (hM0 n) x)
  choose v hv using hChoose
  refine ⟨v, fun n => (hv n).1, ?_⟩
  apply tendsto_iff_dist_tendsto_zero.mpr
  have hM' : Tendsto (fun n => (M n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hM
  have hlim : Tendsto (fun n => (KA : ℝ) * KB / (M n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hM'
  apply tendsto_zero_of_forall_eventually_abs_le 1
  intro ε hε
  filter_upwards [hlim.eventually (ge_mem_nhds (sq_pos_of_pos hε))] with n hn
  rw [one_mul, abs_of_nonneg dist_nonneg]
  exact (sq_le_sq₀ dist_nonneg hε.le).1 ((hv n).2.trans hn)

end Rhone.Diffusion
