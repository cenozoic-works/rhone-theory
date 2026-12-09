/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.MarkovChain.Structured.IslandFixation

/-! # Fixation and absorption in a finite deterministic diploid census schedule -/

@[expose] public section

namespace Rhone.MarkovChain.WrightFisherDiploidCensusAbsorption

open Finset MeasureTheory
open scoped ENNReal Matrix

variable {Phase : Type*} [Fintype Phase] [DecidableEq Phase]

abbrev State (N : Phase → ℕ) := Σ a, Fin (2 * N a + 1)

instance (N : Phase → ℕ) : DiscreteMeasurableSpace (State N) where
  forall_measurableSet s := by
    change @MeasurableSet (State N)
      (⨅ i, (inferInstance : MeasurableSpace (Fin (2 * N i + 1))).map (Sigma.mk i)) s
    exact MeasurableSpace.measurableSet_iInf.2 (fun i =>
      show MeasurableSet (Sigma.mk i ⁻¹' s) from MeasurableSet.of_discrete)

noncomputable def frequency {N : Phase → ℕ} (x : State N) : ℝ :=
  IslandFixation.frequency x.2

def fixed (N : Phase → ℕ) : Finset (State N) :=
  univ.filter (fun x => x.2 = Fin.last (2 * N x.1))

def lost (N : Phase → ℕ) : Finset (State N) :=
  univ.filter (fun x => x.2 = 0)

def boundary (N : Phase → ℕ) : Finset (State N) := fixed N ∪ lost N

noncomputable def transition (N : Phase → ℕ) (advance : Phase → Phase)
    (x y : State N) : ℝ :=
  if x ∈ boundary N then if y = x then 1 else 0
  else if y.1 = advance x.1 then binomRow (2 * N y.1) (frequency x) y.2 else 0

omit [Fintype Phase] [DecidableEq Phase] in
private theorem copies_pos {N : Phase → ℕ} (hN : ∀ a, 0 < N a) (a : Phase) :
    0 < 2 * N a := Nat.mul_pos (by decide) (hN a)

theorem sum_transition_off (N : Phase → ℕ) (advance : Phase → Phase)
    (f : State N → ℝ) {x : State N} (hx : x ∉ boundary N) :
    (∑ y, transition N advance x y * f y) =
      ∑ j : Fin (2 * N (advance x.1) + 1),
        binomRow (2 * N (advance x.1)) (frequency x) j * f ⟨advance x.1, j⟩ := by
  rw [Fintype.sum_sigma]
  have hi (a : Phase) :
      (∑ j : Fin (2 * N a + 1), transition N advance x ⟨a, j⟩ * f ⟨a, j⟩) =
      if a = advance x.1 then
        ∑ j : Fin (2 * N a + 1), binomRow (2 * N a) (frequency x) j * f ⟨a, j⟩
      else 0 := by
    by_cases h : a = advance x.1 <;> simp [transition, hx, h]
  simp_rw [hi]
  simp

noncomputable def chain (N : Phase → ℕ) (hN : ∀ a, 0 < N a)
    (advance : Phase → Phase) : FinChain (State N) where
  P := transition N advance
  nonneg x y := by
    have hp := IslandFixation.frequency_mem (copies_pos hN x.1) x.2
    unfold transition
    split_ifs <;> first | positivity | exact binomRow_nonneg hp.1 hp.2 _
  row_sum x := by
    by_cases hx : x ∈ boundary N
    · simp [transition, hx, eq_comm]
    · have h := sum_transition_off N advance (fun _ => 1) hx
      simp only [mul_one] at h
      rw [h, Fin.sum_univ_eq_sum_range, sum_binomRow]

theorem boundary_absorbing (N : Phase → ℕ) (hN : ∀ a, 0 < N a)
    (advance : Phase → Phase) : (chain N hN advance).IsAbsorbingSet (boundary N) := by
  intro x hx
  change transition N advance x x = 1
  simp [transition, hx]

theorem fixed_absorbing (N : Phase → ℕ) (hN : ∀ a, 0 < N a)
    (advance : Phase → Phase) : (chain N hN advance).IsAbsorbingSet (fixed N) :=
  fun _ hx => boundary_absorbing N hN advance _ (mem_union_left _ hx)

theorem lost_absorbing (N : Phase → ℕ) (hN : ∀ a, 0 < N a)
    (advance : Phase → Phase) : (chain N hN advance).IsAbsorbingSet (lost N) :=
  fun _ hx => boundary_absorbing N hN advance _ (mem_union_right _ hx)

omit [DecidableEq Phase] in
theorem fixed_lost_disjoint (N : Phase → ℕ) (hN : ∀ a, 0 < N a) :
    Disjoint (fixed N) (lost N) := by
  rw [disjoint_left]
  intro x hx hy
  have hf : x.2.val = 2 * N x.1 := by
    simpa [fixed] using congrArg Fin.val (show x.2 = Fin.last (2 * N x.1) by simpa [fixed] using hx)
  have hl : x.2.val = 0 := by
    simpa using congrArg Fin.val (show x.2 = 0 by simpa [lost] using hy)
  have := copies_pos hN x.1
  omega

theorem reaches_boundary (N : Phase → ℕ) (hN : ∀ a, 0 < N a) (advance : Phase → Phase) :
    (chain N hN advance).Reaches (boundary N) := by
  intro x
  by_cases hx : x ∈ boundary N
  · refine ⟨0, x, hx, ?_⟩
    simp [FinChain.stepN_zero]
  have hn' : x.2 ≠ Fin.last (2 * N x.1) := by
    intro he
    exact hx (mem_union_left _ (by simpa [fixed] using he))
  have hp : frequency x < 1 :=
    lt_of_le_of_ne (IslandFixation.frequency_mem (copies_pos hN x.1) x.2).2
      (fun he => hn' ((IslandFixation.frequency_eq_one (copies_pos hN x.1) x.2).1 he))
  let y : State N := ⟨advance x.1, 0⟩
  refine ⟨1, y, mem_union_right _ (by simp [lost, y]), ?_⟩
  rw [FinChain.stepN_one]
  change 0 < transition N advance x y
  simpa [transition, hx, y, binomRow] using
    pow_pos (sub_pos.mpr hp) (2 * N (advance x.1))

theorem frequency_harmonic_off (N : Phase → ℕ) (hN : ∀ a, 0 < N a)
    (advance : Phase → Phase) (x : State N) (hx : x ∉ boundary N) :
    (chain N hN advance).expect frequency x = frequency x := by
  rw [FinChain.expect_apply]
  change (∑ y, transition N advance x y * frequency y) = _
  rw [sum_transition_off N advance frequency hx]
  let d := 2 * N (advance x.1)
  change (∑ j : Fin (d + 1), binomRow d (frequency x) j * ((j : ℝ) / d)) = _
  rw [Fin.sum_univ_eq_sum_range (fun j => binomRow d (frequency x) j * ((j : ℝ) / d))]
  simp only [← mul_div_assoc, ← sum_div, sum_binomRow_mul]
  field_simp [show (d : ℝ) ≠ 0 from Nat.cast_ne_zero.mpr (copies_pos hN _).ne']

theorem fixation_spec (N : Phase → ℕ) (hN : ∀ a, 0 < N a) (advance : Phase → Phase) :
    FixationProbSpec (chain N hN advance) (fixed N) (lost N) :=
  finchain_fixation_prob (fixed_absorbing N hN advance) (lost_absorbing N hN advance)
    (fixed_lost_disjoint N hN) (reaches_boundary N hN advance)

theorem fixation_probability (N : Phase → ℕ) (hN : ∀ a, 0 < N a)
    (advance : Phase → Phase) (x : State N) :
    ((chain N hN advance).pathLaw x).real {ω | ∃ t, ω t ∈ fixed N} = frequency x := by
  refine FinChain.pathLaw_enter_eq_of_harmonicOff (fixed_absorbing N hN advance).isClosedSet
    (lost_absorbing N hN advance).isClosedSet (fixed_lost_disjoint N hN) (reaches_boundary N hN advance)
    (frequency_harmonic_off N hN advance) ?_ ?_ x
  · intro y hy
    exact (IslandFixation.frequency_eq_one (copies_pos hN y.1) y.2).2
      (by simpa [fixed] using hy)
  · intro y hy
    have hl : y.2 = 0 := by simpa [lost] using hy
    simp [frequency, IslandFixation.frequency, hl]

theorem fixation_unique (N : Phase → ℕ) (hN : ∀ a, 0 < N a)
    (advance : Phase → Phase) :
    ∃! h : State N → ℝ,
      (∀ x ∈ fixed N, h x = 1) ∧ (∀ x ∈ lost N, h x = 0) ∧
      (∀ x ∉ boundary N, (chain N hN advance).expect h x = h x) := by
  have hF (x) (hx : x ∈ fixed N) : frequency x = 1 :=
    (IslandFixation.frequency_eq_one (copies_pos hN x.1) x.2).2
      (by simpa [fixed] using hx)
  have hL (x) (hx : x ∈ lost N) : frequency x = 0 := by
    have hx' : x.2 = 0 := by simpa [lost] using hx
    simp [frequency, IslandFixation.frequency, hx']
  refine ⟨frequency, ⟨hF, hL, frequency_harmonic_off N hN advance⟩, ?_⟩
  rintro h ⟨hf, hl, hstep⟩
  apply ((fixed_absorbing N hN advance).isClosedSet.union (lost_absorbing N hN advance).isClosedSet).eq_of_harmonicOff
    (reaches_boundary N hN advance) hstep (frequency_harmonic_off N hN advance)
  intro x hx
  rcases mem_union.mp hx with hx | hx
  · rw [hf _ hx, hF _ hx]
  · rw [hl _ hx, hL _ hx]

open FinChain

theorem mean_absorption_spec (N : Phase → ℕ) (hN : ∀ a, 0 < N a)
    (advance : Phase → Phase) : MeanTimeSpec (chain N hN advance) (boundary N) :=
  finchain_mean_time (boundary_absorbing N hN advance) (reaches_boundary N hN advance)

theorem mean_absorption_eq_path (N : Phase → ℕ) (hN : ∀ a, 0 < N a)
    (advance : Phase → Phase) (x : State N) :
    let C := chain N hN advance
    let B := boundary N
    (∫ ω, (hitTime B ω : ℝ≥0∞).toReal ∂C.pathLaw x) = C.absorbTime B x := by
  let C := chain N hN advance
  let B := boundary N
  have hB : C.IsClosedSet B :=
    (fixed_absorbing N hN advance).isClosedSet.union (lost_absorbing N hN advance).isClosedSet
  have hR := reaches_boundary N hN advance
  have hp : Measurable (pathCost B (fun _ => 1)) := by
    unfold pathCost
    refine Measurable.tsum fun j => ?_
    exact (Measurable.of_discrete (f := fun y => if y ∈ B then (0 : ℝ≥0∞) else ENNReal.ofReal 1)).comp
      (measurable_pi_apply j)
  have hae : (fun ω : ℕ → State N => pathCost B (fun _ => 1) ω) =ᵐ[C.pathLaw x]
      fun ω => (hitTime B ω : ℝ≥0∞) := by
    filter_upwards [hB.ae_stays_mem x] with ω hω
    exact pathCost_one_eq_hitTime hω
  have hm : AEMeasurable (fun ω => (hitTime B ω : ℝ≥0∞)) (C.pathLaw x) :=
    hp.aemeasurable.congr hae
  have hfin : ∀ᵐ ω ∂C.pathLaw x, (hitTime B ω : ℝ≥0∞) < ⊤ := by
    filter_upwards [hB.ae_hitTime_ne_top hR x] with ω hω
    exact lt_top_iff_ne_top.2 (by simpa using hω)
  change (∫ ω, (hitTime B ω : ℝ≥0∞).toReal ∂C.pathLaw x) = C.absorbTime B x
  rw [integral_toReal hm hfin, hB.lintegral_hitTime hR x, ENNReal.toReal_ofReal (absorbTime_nonneg C _ x)]

theorem mean_absorption_unique (N : Phase → ℕ) (hN : ∀ a, 0 < N a)
    (advance : Phase → Phase) :
    let C := chain N hN advance
    let B := boundary N
    ∃! t : State N → ℝ, (∀ x ∈ B, t x = 0) ∧
      (∀ x ∉ B, t x = 1 + ∑ y, C.P x y * t y) ∧
      ∀ x, t x = ∫ ω, (hitTime B ω : ℝ≥0∞).toReal ∂C.pathLaw x := by
  let C := chain N hN advance
  let B := boundary N
  have hB : C.IsClosedSet B :=
    (fixed_absorbing N hN advance).isClosedSet.union (lost_absorbing N hN advance).isClosedSet
  have hR := reaches_boundary N hN advance
  refine ⟨C.absorbTime B, ⟨fun _ hx => hB.absorbTime_of_mem hx,
    fun _ hx => hB.absorbTime_step hR hx,
    fun x => (mean_absorption_eq_path N hN advance x).symm⟩, ?_⟩
  exact fun _ ht => hB.eq_absorbTime_of_step hR ht.1 ht.2.1

def exampleCensus (a : Fin 3) : ℕ := a.val + 1

def exampleAdvance (a : Fin 3) : Fin 3 := ⟨min (a.val + 1) 2, by omega⟩

theorem exampleCensus_fixation_eq :
    ((chain exampleCensus (by intro a; exact Nat.succ_pos a.val) exampleAdvance).pathLaw
      (⟨0, 1⟩ : State exampleCensus)).real {ω | ∃ t, ω t ∈ fixed exampleCensus} = 1 / 2 := by
  rw [fixation_probability]
  norm_num [frequency, IslandFixation.frequency, exampleCensus]

end Rhone.MarkovChain.WrightFisherDiploidCensusAbsorption
