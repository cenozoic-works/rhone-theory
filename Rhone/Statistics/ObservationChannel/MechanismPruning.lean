/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Statistics.EValues.Basic

/-! # Assumption ladders, mechanism-tree pruning, and unprunable fibres -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped MeasureTheory

namespace Rhone.Statistics.EValues

structure AssumptionLadder (Θ : Type*) (k : ℕ) where
  model : Fin (k + 1) → Set Θ
  mono : Monotone model

def excludedSet {Θ Ω : Type*} (M : Set Θ) (E : Θ → Ω → ℝ) (α : ℝ) (ω : Ω) : Set Θ :=
  {θ ∈ M | 1 / α ≤ E θ ω}

theorem ladder_possibility_monotone {Θ Ω : Type*} {k : ℕ}
    (L : AssumptionLadder Θ k) (E : Θ → Ω → ℝ) (α : ℝ) (ω : Ω) :
    Monotone fun i => possibilitySet (L.model i) E α ω := by
  intro i j hij θ ⟨hθM, hlt⟩
  exact ⟨L.mono hij hθM, hlt⟩

theorem ladder_anytime_possibility_monotone {Θ Ω : Type*} {k : ℕ}
    (L : AssumptionLadder Θ k) (E : Θ → ℕ → Ω → ℝ) (α : ℝ) (ω : Ω) :
    Monotone fun i => anytimePossibilitySet (L.model i) E α ω := by
  intro i j hij θ ⟨hθM, hlt⟩
  exact ⟨L.mono hij hθM, hlt⟩

theorem ladder_excluded_monotone {Θ Ω : Type*} {k : ℕ}
    (L : AssumptionLadder Θ k) (E : Θ → Ω → ℝ) (α : ℝ) (ω : Ω) :
    Monotone fun i => excludedSet (L.model i) E α ω := by
  intro i j hij θ ⟨hθM, hge⟩
  exact ⟨L.mono hij hθM, hge⟩

theorem possibilitySet_union_excludedSet {Θ Ω : Type*} (M : Set Θ) (E : Θ → Ω → ℝ)
    (α : ℝ) (ω : Ω) :
    possibilitySet M E α ω ∪ excludedSet M E α ω = M := by
  ext θ
  simp only [Set.mem_union, possibilitySet, excludedSet, Set.mem_ofPred_eq]
  constructor
  · rintro (⟨hM, _⟩ | ⟨hM, _⟩) <;> exact hM
  · intro hM
    rcases lt_or_ge (E θ ω) (1 / α) with hlt | hge
    · exact Or.inl ⟨hM, hlt⟩
    · exact Or.inr ⟨hM, hge⟩

theorem disjoint_possibilitySet_excludedSet {Θ Ω : Type*} (M : Set Θ) (E : Θ → Ω → ℝ)
    (α : ℝ) (ω : Ω) :
    Disjoint (possibilitySet M E α ω) (excludedSet M E α ω) := by
  rw [Set.disjoint_left]
  intro θ ⟨_, hlt⟩ ⟨_, hge⟩
  exact not_lt_of_ge hge hlt

def StratumExcluded {Θ Ω : Type*} (S : Set Θ) (E : Θ → Ω → ℝ) (α : ℝ) (ω : Ω) : Prop :=
  ∀ θ ∈ S, 1 / α ≤ E θ ω

def StratumSurviving {Θ Ω : Type*} (S : Set Θ) (E : Θ → Ω → ℝ) (α : ℝ) (ω : Ω) : Prop :=
  ∃ θ ∈ S, E θ ω < 1 / α

def StratumAnytimeExcluded {Θ Ω : Type*} (S : Set Θ) (E : Θ → ℕ → Ω → ℝ) (α : ℝ)
    (ω : Ω) : Prop :=
  ∀ θ ∈ S, ∃ t : ℕ, 1 / α ≤ E θ t ω

def SharesChannelFiber {Θ Ψ : Type*} (Φ : Θ → Ψ) (S : Set Θ) (θ₀ : Θ) : Prop :=
  ∃ θ ∈ S, Φ θ = Φ θ₀

inductive MechanismStatus where
  | excluded
  | surviving
  | structurallyUnprunable
  deriving DecidableEq

theorem stratumExcluded_iff_disjoint {Θ Ω : Type*} {M S : Set Θ} (hSM : S ⊆ M)
    (E : Θ → Ω → ℝ) (α : ℝ) (ω : Ω) :
    StratumExcluded S E α ω ↔ Disjoint S (possibilitySet M E α ω) := by
  rw [Set.disjoint_left]
  constructor
  · intro h θ hθS ⟨_, hlt⟩
    exact not_lt_of_ge (h θ hθS) hlt
  · intro h θ hθS
    by_contra hlt
    exact h hθS ⟨hSM hθS, not_le.mp hlt⟩

theorem stratumExcluded_iff_sInf_ge {Θ Ω : Type*} {S : Set Θ} (hS : S.Nonempty)
    (E : Θ → Ω → ℝ) {α : ℝ} (hα : 0 < α) (ω : Ω) :
    StratumExcluded S E α ω ↔ 1 / α ≤ sInf ((fun θ => E θ ω) '' S) := by
  constructor
  · intro h
    refine le_csInf (hS.image _) ?_
    rintro _ ⟨θ, hθS, rfl⟩
    exact h θ hθS
  · intro h θ hθS
    have hbdd : BddBelow ((fun θ => E θ ω) '' S) := by
      by_contra hnb
      rw [Real.sInf_of_not_bddBelow hnb] at h
      exact not_lt_of_ge h (one_div_pos.mpr hα)
    exact h.trans (csInf_le hbdd ⟨θ, hθS, rfl⟩)

theorem stratumExcluded_iff_not_surviving {Θ Ω : Type*} (S : Set Θ) (E : Θ → Ω → ℝ)
    (α : ℝ) (ω : Ω) :
    StratumExcluded S E α ω ↔ ¬ StratumSurviving S E α ω := by
  simp [StratumExcluded, StratumSurviving]

theorem structurally_unprunable_survival_bound {Θ Ω : Type*} [MeasurableSpace Ω]
    (Φ : Θ → Measure Ω) (S : Set Θ) (θ₀ : Θ) (E : Θ → Ω → ℝ) {α : ℝ} (hα : 0 < α)
    (hfib : SharesChannelFiber Φ S θ₀)
    (hE : ∀ θ ∈ S, ∃ e : EValue (Φ θ), E θ = e.val) :
    (Φ θ₀).real {ω | StratumExcluded S E α ω} ≤ α := by
  obtain ⟨θ, hθS, hΦ⟩ := hfib
  obtain ⟨e, he⟩ := hE θ hθS
  rw [← hΦ]
  have hsub : {ω | StratumExcluded S E α ω} ⊆ {ω | 1 / α ≤ e.val ω} := by
    intro ω hω
    simpa [he] using hω θ hθS
  have hfin : (Φ θ) {ω | 1 / α ≤ e.val ω} ≠ ⊤ := e.measure_ge_ne_top (one_div_pos.mpr hα)
  exact (measureReal_mono hsub hfin).trans (e.prob_ge_inv_le hα)

theorem structurally_unprunable_anytime_survival_bound {Θ Ω : Type*} [MeasurableSpace Ω]
    {𝒢 : Filtration ℕ ‹MeasurableSpace Ω›} (Φ : Θ → Measure Ω)
    [∀ θ, IsProbabilityMeasure (Φ θ)] (S : Set Θ) (θ₀ : Θ) (E : Θ → ℕ → Ω → ℝ)
    {α : ℝ} (hα : 0 < α) (hfib : SharesChannelFiber Φ S θ₀)
    (hE : ∀ θ ∈ S, ∃ M_θ : TestSupermartingale 𝒢 (Φ θ), E θ = M_θ.process) :
    (Φ θ₀).real {ω | StratumAnytimeExcluded S E α ω} ≤ α := by
  obtain ⟨θ, hθS, hΦ⟩ := hfib
  obtain ⟨M_θ, hM⟩ := hE θ hθS
  rw [← hΦ]
  have hsub : {ω | StratumAnytimeExcluded S E α ω} ⊆
      {ω | ∃ t : ℕ, 1 / α ≤ M_θ.process t ω} := by
    intro ω hω
    simpa [hM] using hω θ hθS
  exact (measureReal_mono hsub).trans (supermartingale_anytime_ville M_θ hα)

theorem structurally_unprunable_anytime_exists_excluded_bound {Θ Ω : Type*} [MeasurableSpace Ω]
    {𝒢 : Filtration ℕ ‹MeasurableSpace Ω›} (Φ : Θ → Measure Ω)
    [∀ θ, IsProbabilityMeasure (Φ θ)] (S : Set Θ) (θ₀ : Θ) (E : Θ → ℕ → Ω → ℝ)
    {α : ℝ} (hα : 0 < α) (hfib : SharesChannelFiber Φ S θ₀)
    (hE : ∀ θ ∈ S, ∃ M_θ : TestSupermartingale 𝒢 (Φ θ), E θ = M_θ.process) :
    (Φ θ₀).real {ω | ∃ t : ℕ, StratumExcluded S (fun θ' => E θ' t) α ω} ≤ α := by
  have hsub : {ω | ∃ t : ℕ, StratumExcluded S (fun θ' => E θ' t) α ω} ⊆
      {ω | StratumAnytimeExcluded S E α ω} := by
    intro ω ⟨t, ht⟩ θ hθS
    exact ⟨t, ht θ hθS⟩
  exact (measureReal_mono hsub).trans
    (structurally_unprunable_anytime_survival_bound Φ S θ₀ E hα hfib hE)

noncomputable def classifyMechanism {Θ Ω Ψ : Type*}
    (Φ : Θ → Ψ) (M S : Set Θ) (θ₀ : Θ) (E : Θ → Ω → ℝ) (α : ℝ) (ω : Ω) :
    MechanismStatus := by
  classical
  exact if Disjoint S (possibilitySet M E α ω) then
    .excluded
  else if SharesChannelFiber Φ S θ₀ then
    .structurallyUnprunable
  else
    .surviving

theorem classifyMechanism_eq_excluded_iff {Θ Ω Ψ : Type*}
    (Φ : Θ → Ψ) (M S : Set Θ) (θ₀ : Θ) (E : Θ → Ω → ℝ) (α : ℝ) (ω : Ω) :
    classifyMechanism Φ M S θ₀ E α ω = .excluded ↔
      Disjoint S (possibilitySet M E α ω) := by
  classical
  unfold classifyMechanism
  split_ifs <;> simp_all

theorem classifyMechanism_eq_structurallyUnprunable_iff {Θ Ω Ψ : Type*}
    (Φ : Θ → Ψ) (M S : Set Θ) (θ₀ : Θ) (E : Θ → Ω → ℝ) (α : ℝ) (ω : Ω) :
    classifyMechanism Φ M S θ₀ E α ω = .structurallyUnprunable ↔
      ¬ Disjoint S (possibilitySet M E α ω) ∧ SharesChannelFiber Φ S θ₀ := by
  classical
  unfold classifyMechanism
  split_ifs <;> simp_all

theorem classifyMechanism_eq_surviving_iff {Θ Ω Ψ : Type*}
    (Φ : Θ → Ψ) (M S : Set Θ) (θ₀ : Θ) (E : Θ → Ω → ℝ) (α : ℝ) (ω : Ω) :
    classifyMechanism Φ M S θ₀ E α ω = .surviving ↔
      ¬ Disjoint S (possibilitySet M E α ω) ∧ ¬ SharesChannelFiber Φ S θ₀ := by
  classical
  unfold classifyMechanism
  split_ifs <;> simp_all

theorem classifyMechanism_excluded_prob_le {Θ Ω : Type*} [MeasurableSpace Ω]
    (Φ : Θ → Measure Ω) {M S : Set Θ} (hSM : S ⊆ M) (θ₀ : Θ) (E : Θ → Ω → ℝ)
    {α : ℝ} (hα : 0 < α) (hfib : SharesChannelFiber Φ S θ₀)
    (hE : ∀ θ ∈ S, ∃ e : EValue (Φ θ), E θ = e.val) :
    (Φ θ₀).real {ω | classifyMechanism Φ M S θ₀ E α ω = .excluded} ≤ α := by
  have hset : {ω | classifyMechanism Φ M S θ₀ E α ω = .excluded} =
      {ω | StratumExcluded S E α ω} := by
    ext ω
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, classifyMechanism_eq_excluded_iff,
      ← stratumExcluded_iff_disjoint hSM]
  rw [hset]
  exact structurally_unprunable_survival_bound Φ S θ₀ E hα hfib hE

end Rhone.Statistics.EValues
