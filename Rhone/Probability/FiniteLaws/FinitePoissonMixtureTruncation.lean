/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Probability.FiniteLaws.FinitePoissonMixtureLimit

/-! # Removing a probabilistic truncation from finite Poisson mixtures -/

@[expose] public section

namespace Rhone.Probability

open Filter MeasureTheory ProbabilityTheory Rhone.MarkovChain
open scoped NNReal ENNReal Topology

variable {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]

noncomputable def firstSuccessfulTruncation {E : Type*} (good : ℕ → Ω → Prop)
    (f : ℕ → Ω → E) (default : E) (x : Ω) : E := by
  classical
  exact if h : ∃ n, good n x then f (Nat.find h) x else default

theorem measurable_firstSuccessfulTruncation {E : Type*} [MeasurableSpace E]
    (good : ℕ → Ω → Prop) (f : ℕ → Ω → E) (default : E)
    (hg : ∀ n, MeasurableSet {x | good n x}) (hf : ∀ n, Measurable (f n)) :
    Measurable (firstSuccessfulTruncation good f default) := by
  classical
  let success : Set Ω := ⋃ n, {x | good n x}
  have hs : MeasurableSet success := MeasurableSet.iUnion hg
  have hex (x : Ω) : ∃ n, good n x ∨ x ∉ success := by
    by_cases hx : x ∈ success
    · obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hx
      exact ⟨n, Or.inl hn⟩
    · exact ⟨0, Or.inr hx⟩
  have hm : Measurable (fun x => f (Nat.find (hex x)) x) :=
    Measurable.find (p := fun n x => good n x ∨ x ∉ success)
      hf (fun n => (hg n).union hs.compl) hex
  have heq : success.piecewise (fun x => f (Nat.find (hex x)) x) (fun _ => default) =
      firstSuccessfulTruncation good f default := by
    funext x
    by_cases hx : x ∈ success
    · have h : ∃ n, good n x := by
        obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hx
        exact ⟨n, hn⟩
      have he : Nat.find (hex x) = Nat.find h :=
        le_antisymm (Nat.find_min' (hex x) (Or.inl (Nat.find_spec h)))
          (Nat.find_min' h ((Nat.find_spec (hex x)).resolve_right (not_not_intro hx)))
      simp only [Set.piecewise_eq_of_mem success _ _ hx, firstSuccessfulTruncation,
        dite_eq_left h, he]
    · have hn : ¬ ∃ n, good n x := fun ⟨n, hn⟩ => hx (Set.mem_iUnion.mpr ⟨n, hn⟩)
      simp only [Set.piecewise_eq_of_notMem success _ _ hx, firstSuccessfulTruncation,
        dite_eq_right hn]
  rw [← heq]
  exact hm.piecewise hs measurable_const

omit [MeasurableSpace Ω] in
theorem firstSuccessfulTruncation_eq_of_success {E : Type*} (good : ℕ → Ω → Prop)
    (f : ℕ → Ω → E) (default : E) (x : Ω) (n : ℕ) (hn : good n x)
    (hstable : ∀ m ≤ n, good m x → f m x = f n x) :
    firstSuccessfulTruncation good f default x = f n x := by
  classical
  have h : ∃ n, good n x := ⟨n, hn⟩
  simpa only [firstSuccessfulTruncation, dite_eq_left h] using
    hstable (Nat.find h) (Nat.find_min' h hn) (Nat.find_spec h)

private theorem finitePoissonCountMixture_map_real_apply (rate : ℝ≥0)
    (μ : ProbabilityMeasure Ω) {f : Ω → ι → ℝ} (hf : Measurable f) (A : Set (ι → ℕ)) :
    (finitePoissonCountMixture rate (μ.map f)).toMeasure.real A =
      ∫ x, (finitePoissonCountKernel rate (f x)).real A ∂μ.toMeasure := by
  let K := finitePoissonCountKernel (ι := ι) rate
  have hA : MeasurableSet A := MeasurableSet.of_discrete
  change ((K ∘ₘ Measure.map f μ.toMeasure) A).toReal = _
  rw [Measure.bind_apply hA K.aemeasurable, ← integral_toReal
    (K.measurable_coe hA).aemeasurable (Eventually.of_forall fun x => measure_lt_top (K x) _)]
  exact integral_map hf.aemeasurable ((K.measurable_coe hA).ennreal_toReal).aestronglyMeasurable

theorem abs_finitePoissonCountMixture_map_real_sub_le (rate : ℝ≥0)
    (μ : ProbabilityMeasure Ω) {f g : Ω → ι → ℝ} (hf : Measurable f) (hg : Measurable g)
    {bad : Set Ω} (hbad : MeasurableSet bad) (he : ∀ᵐ x ∂μ.toMeasure, x ∉ bad → f x = g x)
    (A : Set (ι → ℕ)) :
    |(finitePoissonCountMixture rate (μ.map f)).toMeasure.real A -
      (finitePoissonCountMixture rate (μ.map g)).toMeasure.real A| ≤
        μ.toMeasure.real bad := by
  let F (x : Ω) := (finitePoissonCountKernel rate (f x)).real A
  let G (x : Ω) := (finitePoissonCountKernel rate (g x)).real A
  have hA : MeasurableSet A := MeasurableSet.of_discrete
  have meas (z : Ω → ι → ℝ) (hz : Measurable z) :
      Measurable (fun x => (finitePoissonCountKernel rate (z x)).real A) :=
    ((Kernel.measurable_coe _ hA).ennreal_toReal).comp hz
  have bounded (z : Ω → ι → ℝ) (x : Ω) :
      ‖(finitePoissonCountKernel rate (z x)).real A‖ ≤ 1 := by
    rw [Real.norm_of_nonneg measureReal_nonneg]
    exact measureReal_le_one
  have hF : Integrable F μ.toMeasure :=
    Integrable.of_bound (meas f hf).aestronglyMeasurable 1
      (Eventually.of_forall (bounded f))
  have hG : Integrable G μ.toMeasure :=
    Integrable.of_bound (meas g hg).aestronglyMeasurable 1
      (Eventually.of_forall (bounded g))
  have hind : Integrable (bad.indicator (fun _ : Ω => (1 : ℝ))) μ.toMeasure :=
    (integrable_const _).indicator hbad
  rw [finitePoissonCountMixture_map_real_apply rate μ hf,
    finitePoissonCountMixture_map_real_apply rate μ hg]
  change |(∫ x, F x ∂μ.toMeasure) - (∫ x, G x ∂μ.toMeasure)| ≤ _
  rw [← integral_sub hF hG]
  refine (abs_integral_le_integral_abs (f := F - G)).trans ?_
  calc
    _ ≤ ∫ x, bad.indicator (fun _ : Ω => (1 : ℝ)) x ∂μ.toMeasure := by
      apply integral_mono_ae (hF.sub hG).abs hind
      filter_upwards [he] with x hx
      change |F x - G x| ≤ _
      by_cases hm : x ∈ bad
      · rw [Set.indicator_of_mem hm, abs_le]
        have hf₀ : 0 ≤ F x := measureReal_nonneg
        have hg₀ : 0 ≤ G x := measureReal_nonneg
        have hf₁ : F x ≤ 1 := measureReal_le_one
        have hg₁ : G x ≤ 1 := measureReal_le_one
        constructor <;> linarith
      · simp [F, G, hx hm, hm]
    _ = μ.toMeasure.real bad := by
      rw [integral_indicator hbad, setIntegral_const, smul_eq_mul, mul_one]

theorem tendsto_measureReal_of_ae_eventually_notMem (μ : ProbabilityMeasure Ω)
    (bad : ℕ → Set Ω) (hb : ∀ m, MeasurableSet (bad m))
    (h : ∀ᵐ x ∂μ.toMeasure, ∀ᶠ m in atTop, x ∉ bad m) :
    Tendsto (fun m => μ.toMeasure.real (bad m)) atTop (𝓝 0) := by
  let envelope (m : ℕ) : Set Ω := ⋃ n : ℕ, ⋃ (_ : m ≤ n), bad n
  have hm (m : ℕ) : MeasurableSet (envelope m) :=
    MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun _ => hb n
  have hanti : Antitone envelope := by
    intro m n hmn x hx
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hx
    obtain ⟨hnk, hbad⟩ := Set.mem_iUnion.mp hk
    exact Set.mem_iUnion.mpr ⟨k, Set.mem_iUnion.mpr ⟨hmn.trans hnk, hbad⟩⟩
  have ha : ∀ᵐ x ∂μ.toMeasure, x ∉ ⋂ m : ℕ, envelope m := by
    filter_upwards [h] with x hx
    obtain ⟨m, hm⟩ := eventually_atTop.mp hx
    intro hmem
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp (Set.mem_iInter.mp hmem m)
    obtain ⟨hmn, hn⟩ := Set.mem_iUnion.mp hn
    exact hm n hmn hn
  have hn : μ.toMeasure (⋂ m : ℕ, envelope m) = 0 := by
    have he : {x | ¬ x ∉ ⋂ m : ℕ, envelope m} = ⋂ m : ℕ, envelope m := by ext; simp
    rw [← he]
    exact ae_iff.mp ha
  have hlim := tendsto_measure_iInter_atTop (μ := μ.toMeasure)
    (fun n => (hm n).nullMeasurableSet) hanti ⟨0, measure_ne_top _ _⟩
  rw [hn] at hlim
  have hc := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hlim
  simp only [ENNReal.toReal_zero] at hc
  apply squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_ hc
  refine Eventually.of_forall fun m =>
    measureReal_mono (h₂ := measure_ne_top μ.toMeasure (envelope m)) ?_
  intro x hx
  exact Set.mem_iUnion.mpr ⟨m, Set.mem_iUnion.mpr ⟨le_rfl, hx⟩⟩

theorem eventually_uniform_event_of_truncation
    {X : Type*} [MeasurableSpace X]
    (μ : ℕ → ProbabilityMeasure X) (ν : ProbabilityMeasure X)
    (μcut : ℕ → ℕ → ProbabilityMeasure X) (νcut : ℕ → ProbabilityMeasure X)
    (hcut : ∀ m {ε : ℝ}, 0 < ε → ∀ᶠ n in atTop, ∀ A : Set X,
      |(μcut m n).toMeasure.real A - (νcut m).toMeasure.real A| < ε)
    (herr : ∀ {ε : ℝ}, 0 < ε → ∃ m : ℕ,
      (∀ A : Set X, |ν.toMeasure.real A - (νcut m).toMeasure.real A| < ε) ∧
      (∀ᶠ n in atTop, ∀ A : Set X,
        |(μ n).toMeasure.real A - (μcut m n).toMeasure.real A| < ε))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ A : Set X, |(μ n).toMeasure.real A - ν.toMeasure.real A| < ε := by
  have hp : 0 < ε / 3 := by positivity
  obtain ⟨m, hν, hμ⟩ := herr hp
  filter_upwards [hμ, hcut m hp] with n hn hc
  intro A
  have he : (μ n).toMeasure.real A - ν.toMeasure.real A =
      ((μ n).toMeasure.real A - (μcut m n).toMeasure.real A) +
      ((μcut m n).toMeasure.real A - (νcut m).toMeasure.real A) -
      (ν.toMeasure.real A - (νcut m).toMeasure.real A) := by ring
  rw [he]
  refine (abs_sub _ _).trans_lt ?_
  have h := abs_add_le ((μ n).toMeasure.real A - (μcut m n).toMeasure.real A)
    ((μcut m n).toMeasure.real A - (νcut m).toMeasure.real A)
  linarith [hn A, hc A, hν A]

end Rhone.Probability
