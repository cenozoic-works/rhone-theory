/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Martingale.Basic
public import Mathlib.Probability.Martingale.OptionalStopping
public import Rhone.Statistics.DependenceBudget.Transfer
public import Rhone.Statistics.DependentPairedTest.FiniteProbability

/-! # Certified confidence sets, e-values, and Ville's inequality -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal MeasureTheory Topology

namespace Rhone.Statistics.EValues

structure EValue {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) where
  val : Ω → ℝ
  measurable : Measurable val
  nonneg : ∀ ω, 0 ≤ val ω
  integrable : Integrable val P
  expect_le_one : ∫ ω, val ω ∂P ≤ 1

theorem EValue.measure_ge_ne_top {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (e : EValue P) {c : ℝ} (hc : 0 < c) :
    P {ω | c ≤ e.val ω} ≠ ⊤ := by
  have hle : ENNReal.ofReal c * P {ω | c ≤ e.val ω} ≤
      ∫⁻ ω, ENNReal.ofReal (e.val ω) ∂P := by
    have hset : {ω | c ≤ e.val ω} = {ω | ENNReal.ofReal c ≤ ENNReal.ofReal (e.val ω)} := by
      ext ω
      simp [ENNReal.ofReal_le_ofReal_iff (e.nonneg ω)]
    rw [hset]
    exact mul_meas_ge_le_lintegral₀ (e.measurable.ennreal_ofReal.aemeasurable) (ENNReal.ofReal c)
  have hlt : ∫⁻ ω, ENNReal.ofReal (e.val ω) ∂P < ⊤ :=
    e.integrable.lintegral_lt_top
  intro htop
  rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hc).ne'] at hle
  exact (hlt.trans_le hle).false

theorem EValue.markov_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (e : EValue P) {c : ℝ} (hc : 0 < c) :
    P.real {ω | c ≤ e.val ω} ≤ 1 / c := by
  have hmarkov : c * P.real {ω | c ≤ e.val ω} ≤ ∫ ω, e.val ω ∂P :=
    mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall e.nonneg) e.integrable c
  exact (le_div_iff₀' hc).mpr (hmarkov.trans e.expect_le_one)

theorem EValue.prob_ge_inv_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (e : EValue P) {α : ℝ} (hα : 0 < α) :
    P.real {ω | 1 / α ≤ e.val ω} ≤ α := by
  simpa [one_div_one_div] using e.markov_le (one_div_pos.mpr hα)

structure FiniteEValue {X : Type*} [Fintype X] (P : DependenceBudget.Law X) where
  val : X → ℝ
  nonneg : ∀ x, 0 ≤ val x
  expect_le_one : DependenceBudget.rejection P val ≤ 1

theorem FiniteEValue.markov_le {X : Type*} [Fintype X] {P : DependenceBudget.Law X}
    (e : FiniteEValue P) {c : ℝ} (hc : 0 < c) :
    DependentPairedTest.probability P (fun x => c ≤ e.val x) ≤ 1 / c :=
  (DependentPairedTest.finite_markov P e.val e.nonneg hc).trans
    (div_le_div_of_nonneg_right e.expect_le_one hc.le)

theorem FiniteEValue.prob_ge_le {X : Type*} [Fintype X] {P : DependenceBudget.Law X}
    (e : FiniteEValue P) {α : ℝ} (hα : 0 < α) :
    DependentPairedTest.probability P (fun x => 1 / α ≤ e.val x) ≤ α := by
  simpa [one_div_one_div] using e.markov_le (one_div_pos.mpr hα)

structure TestSupermartingale {Ω : Type*} [MeasurableSpace Ω]
    (𝒢 : Filtration ℕ ‹MeasurableSpace Ω›) (P : Measure Ω) [IsProbabilityMeasure P] where
  process : ℕ → Ω → ℝ
  supermartingale : Supermartingale process 𝒢 P
  nonneg : ∀ t ω, 0 ≤ process t ω
  init_le_one : ∫ ω, process 0 ω ∂P ≤ 1

theorem TestSupermartingale.expected_stoppedValue_le {Ω : Type*} [MeasurableSpace Ω]
    {𝒢 : Filtration ℕ ‹MeasurableSpace Ω›} {P : Measure Ω} [IsProbabilityMeasure P]
    (M : TestSupermartingale 𝒢 P) {τ : Ω → ℕ∞} (hτ : IsStoppingTime 𝒢 τ)
    {n : ℕ} (hbdd : ∀ ω, τ ω ≤ n) :
    ∫ ω, stoppedValue M.process τ ω ∂P ≤ 1 := by
  have hsub : Submartingale (-M.process) 𝒢 P := M.supermartingale.neg
  have hle0 : (fun _ : Ω => ((0 : ℕ) : WithTop ℕ)) ≤ τ := by
    intro ω
    cases h : τ ω with
    | top => exact le_top
    | coe k => exact WithTop.coe_le_coe.mpr (Nat.zero_le k)
  have hmono : ∫ ω, -M.process 0 ω ∂P ≤ ∫ ω, -stoppedValue M.process τ ω ∂P :=
    hsub.expected_stoppedValue_mono (isStoppingTime_const 𝒢 0) hτ hle0 hbdd
  rw [integral_neg, integral_neg, neg_le_neg_iff] at hmono
  exact hmono.trans M.init_le_one

theorem TestSupermartingale.finite_horizon_ville {Ω : Type*} [MeasurableSpace Ω]
    {𝒢 : Filtration ℕ ‹MeasurableSpace Ω›} {P : Measure Ω} [IsProbabilityMeasure P]
    (M : TestSupermartingale 𝒢 P) (n : ℕ) {α : ℝ} (hα : 0 < α) :
    P.real {ω | ∃ t ≤ n, 1 / α ≤ M.process t ω} ≤ α := by
  let s : Set ℝ := {y : ℝ | 1 / α ≤ y}
  let τ : Ω → ℕ∞ := fun ω => (hittingBtwn M.process s 0 n ω : ℕ)
  have hτ : IsStoppingTime 𝒢 τ :=
    M.supermartingale.stronglyAdapted.adapted.isStoppingTime_hittingBtwn measurableSet_Ici
  have hbdd : ∀ ω, τ ω ≤ n := fun ω =>
    WithTop.coe_le_coe.mpr (hittingBtwn_le (u := M.process) (s := s) (n := 0) (m := n) ω)
  have hint_neg : Integrable (stoppedValue (-M.process) τ) P :=
    M.supermartingale.neg.integrable_stoppedValue hτ hbdd
  have hint : Integrable (stoppedValue M.process τ) P := by
    have heq : stoppedValue M.process τ = -stoppedValue (-M.process) τ := by
      ext ω
      simp [stoppedValue]
    rw [heq]
    exact hint_neg.neg
  have hsub : {ω | ∃ t ≤ n, 1 / α ≤ M.process t ω} ⊆
      {ω | 1 / α ≤ stoppedValue M.process τ ω} := by
    intro ω ⟨t, htn, ht⟩
    have hex : ∃ j ∈ Set.Icc 0 n, M.process j ω ∈ s := ⟨t, ⟨Nat.zero_le t, htn⟩, ht⟩
    simpa [stoppedValue, τ, s] using hittingBtwn_mem_set hex
  have hnonneg : 0 ≤ᵐ[P] stoppedValue M.process τ :=
    Eventually.of_forall fun ω => M.nonneg _ ω
  have hmarkov : (1 / α) * P.real {ω | 1 / α ≤ stoppedValue M.process τ ω} ≤
      ∫ ω, stoppedValue M.process τ ω ∂P :=
    mul_meas_ge_le_integral_of_nonneg hnonneg hint (1 / α)
  have hstop : ∫ ω, stoppedValue M.process τ ω ∂P ≤ 1 :=
    M.expected_stoppedValue_le hτ hbdd
  have hle : P.real {ω | 1 / α ≤ stoppedValue M.process τ ω} ≤ α := by
    have h := (le_div_iff₀' (one_div_pos.mpr hα)).mpr (hmarkov.trans hstop)
    simpa [one_div_one_div] using h
  exact (measureReal_mono hsub).trans hle

theorem supermartingale_anytime_ville {Ω : Type*} [MeasurableSpace Ω]
    {𝒢 : Filtration ℕ ‹MeasurableSpace Ω›} {P : Measure Ω} [IsProbabilityMeasure P]
    (M : TestSupermartingale 𝒢 P) {α : ℝ} (hα : 0 < α) :
    P.real {ω | ∃ t : ℕ, 1 / α ≤ M.process t ω} ≤ α := by
  let A : ℕ → Set Ω := fun n => {ω | ∃ t ≤ n, 1 / α ≤ M.process t ω}
  have hmono : Monotone A := fun m n hmn ω ⟨t, htm, ht⟩ => ⟨t, htm.trans hmn, ht⟩
  have hU : {ω | ∃ t : ℕ, 1 / α ≤ M.process t ω} = ⋃ n : ℕ, A n := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, A]
    exact ⟨fun ⟨t, ht⟩ => ⟨t, t, le_rfl, ht⟩, fun ⟨_, t, _, ht⟩ => ⟨t, ht⟩⟩
  have hbound : ∀ n : ℕ, P (A n) ≤ ENNReal.ofReal α := by
    intro n
    have hfin := M.finite_horizon_ville n hα
    rw [← ENNReal.ofReal_toReal (measure_ne_top P (A n))]
    exact ENNReal.ofReal_le_ofReal hfin
  have hlim : Tendsto (P ∘ A) atTop (𝓝 (P (⋃ n, A n))) :=
    tendsto_measure_iUnion_atTop hmono
  have hle : P (⋃ n, A n) ≤ ENNReal.ofReal α :=
    le_of_tendsto hlim (Eventually.of_forall hbound)
  rw [hU, measureReal_def]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq (ENNReal.toReal_ofReal hα.le)

theorem supermartingale_anytime_ville_stopped {Ω : Type*} [MeasurableSpace Ω]
    {𝒢 : Filtration ℕ ‹MeasurableSpace Ω›} {P : Measure Ω} [IsProbabilityMeasure P]
    (M : TestSupermartingale 𝒢 P) (τ : Ω → ℕ) {α : ℝ} (hα : 0 < α) :
    P.real {ω | 1 / α ≤ M.process (τ ω) ω} ≤ α := by
  have hsub : {ω | 1 / α ≤ M.process (τ ω) ω} ⊆ {ω | ∃ t : ℕ, 1 / α ≤ M.process t ω} :=
    fun ω hω => ⟨τ ω, hω⟩
  exact (measureReal_mono hsub).trans (supermartingale_anytime_ville M hα)

def possibilitySet {Θ Ω : Type*} (M : Set Θ) (E : Θ → Ω → ℝ) (α : ℝ) (ω : Ω) : Set Θ :=
  {θ ∈ M | E θ ω < 1 / α}

def anytimePossibilitySet {Θ Ω : Type*} (M : Set Θ) (E : Θ → ℕ → Ω → ℝ) (α : ℝ) (ω : Ω) :
    Set Θ :=
  {θ ∈ M | ∀ t, E θ t ω < 1 / α}

def runningPossibilitySet {Θ Ω : Type*} (M : Set Θ) (E : Θ → ℕ → Ω → ℝ) (α : ℝ) (T : ℕ)
    (ω : Ω) : Set Θ :=
  {θ ∈ M | ∀ t ≤ T, E θ t ω < 1 / α}

theorem possibilitySet_coverage {Θ Ω : Type*} [MeasurableSpace Ω]
    {M : Set Θ} {E : Θ → Ω → ℝ} {P : Θ → Measure Ω} {θ : Θ}
    (hθ : θ ∈ M) (e : EValue (P θ)) (he : E θ = e.val) {α : ℝ} (hα : 0 < α) :
    (P θ).real {ω | θ ∉ possibilitySet M E α ω} ≤ α := by
  have hset : {ω | θ ∉ possibilitySet M E α ω} = {ω | 1 / α ≤ e.val ω} := by
    ext ω
    simp [possibilitySet, hθ, he]
  rw [hset]
  exact e.prob_ge_inv_le hα

theorem possibilitySet_finite_coverage {Θ X : Type*} [Fintype X]
    {M : Set Θ} {E : Θ → X → ℝ} {P : Θ → DependenceBudget.Law X} {θ : Θ}
    (hθ : θ ∈ M) (e : FiniteEValue (P θ)) (he : E θ = e.val) {α : ℝ} (hα : 0 < α) :
    DependentPairedTest.probability (P θ) (fun x => θ ∉ possibilitySet M E α x) ≤ α := by
  have hpred : (fun x => θ ∉ possibilitySet M E α x) = (fun x => 1 / α ≤ e.val x) := by
    funext x
    simp [possibilitySet, hθ, he]
  rw [hpred]
  exact e.prob_ge_le hα

theorem possibilitySet_anytime_coverage {Θ Ω : Type*} [MeasurableSpace Ω]
    {𝒢 : Filtration ℕ ‹MeasurableSpace Ω›} {M : Set Θ} {E : Θ → ℕ → Ω → ℝ}
    {P : Θ → Measure Ω} {θ : Θ} [IsProbabilityMeasure (P θ)]
    (hθ : θ ∈ M) (M_θ : TestSupermartingale 𝒢 (P θ)) (hE : E θ = M_θ.process)
    {α : ℝ} (hα : 0 < α) :
    (P θ).real {ω | θ ∉ anytimePossibilitySet M E α ω} ≤ α ∧
      (P θ).real {ω | ∃ t, θ ∉ possibilitySet M (fun θ' => E θ' t) α ω} ≤ α := by
  have hset₁ : {ω | θ ∉ anytimePossibilitySet M E α ω} =
      {ω | ∃ t : ℕ, 1 / α ≤ M_θ.process t ω} := by
    ext ω
    simp [anytimePossibilitySet, hθ, hE]
  have hset₂ : {ω | ∃ t, θ ∉ possibilitySet M (fun θ' => E θ' t) α ω} =
      {ω | ∃ t : ℕ, 1 / α ≤ M_θ.process t ω} := by
    ext ω
    simp [possibilitySet, hθ, hE]
  rw [hset₁, hset₂]
  exact ⟨supermartingale_anytime_ville M_θ hα, supermartingale_anytime_ville M_θ hα⟩

theorem possibilitySet_mono_alpha {Θ Ω : Type*} (M : Set Θ) (E : Θ → Ω → ℝ)
    {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hle : α₁ ≤ α₂) (ω : Ω) :
    possibilitySet M E α₂ ω ⊆ possibilitySet M E α₁ ω := by
  intro θ ⟨hθM, hlt⟩
  exact ⟨hθM, hlt.trans_le (one_div_le_one_div_of_le hα₁ hle)⟩

theorem anytimePossibilitySet_mono_alpha {Θ Ω : Type*} (M : Set Θ) (E : Θ → ℕ → Ω → ℝ)
    {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hle : α₁ ≤ α₂) (ω : Ω) :
    anytimePossibilitySet M E α₂ ω ⊆ anytimePossibilitySet M E α₁ ω := by
  intro θ ⟨hθM, hlt⟩
  exact ⟨hθM, fun t => (hlt t).trans_le (one_div_le_one_div_of_le hα₁ hle)⟩

theorem anytimePossibilitySet_eq_iInter {Θ Ω : Type*} (M : Set Θ) (E : Θ → ℕ → Ω → ℝ)
    (α : ℝ) (ω : Ω) :
    anytimePossibilitySet M E α ω = ⋂ t : ℕ, possibilitySet M (fun θ => E θ t) α ω := by
  ext θ
  simp only [anytimePossibilitySet, possibilitySet, Set.mem_iInter, Set.mem_ofPred_eq]
  exact ⟨fun ⟨hM, h⟩ t => ⟨hM, h t⟩, fun h => ⟨(h 0).1, fun t => (h t).2⟩⟩

theorem runningPossibilitySet_antitone {Θ Ω : Type*} (M : Set Θ) (E : Θ → ℕ → Ω → ℝ)
    (α : ℝ) (ω : Ω) :
    Antitone fun T => runningPossibilitySet M E α T ω := by
  intro T₁ T₂ hT θ ⟨hθM, hlt⟩
  exact ⟨hθM, fun t ht => hlt t (ht.trans hT)⟩

end Rhone.Statistics.EValues
