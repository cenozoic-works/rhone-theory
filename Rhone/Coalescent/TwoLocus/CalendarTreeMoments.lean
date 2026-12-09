/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.ArgLumping
public import Rhone.Coalescent.VariableSize.VariableSizeTreeMoments

/-! # Height and ancestral branch length of a calendar-changed trimmed two-locus ARG -/

@[expose] public section
namespace Rhone.Coalescent.TwoLocusCalendarTreeMoments

open MeasureTheory Finset Set MarkovChain TwoLocusGenealogy ArgLumping
open scoped ENNReal Matrix

local instance (n : ℕ) : MeasurableSpace (Sts n) := ⊤
local instance (n : ℕ) : DiscreteMeasurableSpace (Sts n) := ⟨fun _ => trivial⟩
local instance (n : ℕ) : TopologicalSpace (Sts n) := ⊥
local instance (n : ℕ) : DiscreteTopology (Sts n) := ⟨rfl⟩

noncomputable def trimmedChain (n : ℕ) (ρ : ℝ) (hρ : 0 ≤ ρ) : RateChain (Sts n) where
  Q := Qlit ρ
  off_diag_nonneg _ _ h := by
    rw [Qlit, ite_eq_right h]
    unfold qOff
    positivity
  row_sum := sum_row_Qlit ρ

def emptyState (n : ℕ) : Sts n := by
  refine ⟨∅, ⟨⟨?_, ?_, ?_⟩, ?_, ?_, Or.inl ?_, Or.inl ?_⟩⟩ <;> simp

def jointEnd (n : ℕ) : Finset (Sts n) := {emptyState n}

theorem jointEnd_isClosed (n : ℕ) (ρ : ℝ) (hρ : 0 ≤ ρ) :
    (trimmedChain n ρ hρ).jumpChain.IsClosedSet (jointEnd n) := by
  apply RateChain.isClosedSet_jumpChain
  intro L hL M hM
  have hEq : L = emptyState n := mem_singleton.mp hL
  subst L
  have hNe : emptyState n ≠ M := fun h => hM (mem_singleton.mpr h.symm)
  change Qlit ρ (emptyState n) M = 0
  rw [Qlit, ite_eq_right hNe]
  rw [qOff, show (emptyState n).val = ∅ from rfl, Finset.offDiag_empty]
  simp [recLins]

def sampleStart (n : ℕ) (hn : 2 ≤ n) : FinChain.Transient (jointEnd n) := by
  refine ⟨⟨x0 n, inv_x0 hn⟩, ?_⟩
  intro h
  have hEq := congrArg Subtype.val (mem_singleton.mp h)
  let i : Fin n := ⟨0, by omega⟩
  have hi : ({i}, {i}) ∈ x0 n := mem_x0.mpr ⟨i, rfl⟩
  change x0 n = ∅ at hEq
  simp [hEq] at hi

noncomputable def heightReward {n : ℕ} (L : Sts n) : ℝ≥0∞ :=
  if L ∈ jointEnd n then 0 else 1

noncomputable def lengthReward {n : ℕ} (L : Sts n) : ℝ≥0∞ :=
  L.val.card

noncomputable def transientFlow {S : Type} [Fintype S] [DecidableEq S]
    (R : RateChain S) (B : Finset S) (t : ℝ) :
    Matrix (FinChain.Transient B) (FinChain.Transient B) ℝ :=
  NormedSpace.exp (t • R.transientGenerator B)

private theorem mean_before_jointEnd {n : ℕ} (hn : 2 ≤ n) (ρ : ℝ) (hρ : 0 ≤ ρ)
    {ν : ℝ → ℝ} (hν : IsSizeFunction ν) (r : Sts n → ℝ≥0∞)
    (hr : ∀ L ∈ jointEnd n, r L = 0) :
    let R := trimmedChain n ρ hρ
    let x := sampleStart n hn
    lintegral (R.jumpHoldLaw x.1) (R.timeChangedCost (blockCalendarClock ν) r) =
      ∫⁻ t in Ioi 0, ∑ y : FinChain.Transient (jointEnd n),
        r y.1 * ENNReal.ofReal (transientFlow R (jointEnd n) (cumIntensity ν t) x y) := by
  intro R x
  rw [R.lintegral_timeChangedCost_active (jointEnd_isClosed n ρ hρ) x (blockCalendarClock ν)
    hν.blockCalendarClock_measurable r hr]
  exact setLIntegral_congr_fun measurableSet_Ioi fun t ht => by
    rw [hν.coe_blockCalendarClock (mem_Ioi.mp ht).le]
    rfl

/-- Source: spence_kamm_song2016, Thm. 2.1, p. 3. -/
theorem mean_joint_height {n : ℕ} (hn : 2 ≤ n) (ρ : ℝ) (hρ : 0 ≤ ρ)
    {ν : ℝ → ℝ} (hν : IsSizeFunction ν) :
    let R := trimmedChain n ρ hρ
    let x := sampleStart n hn
    lintegral (R.jumpHoldLaw x.1) (R.timeChangedCost (blockCalendarClock ν) heightReward) =
      ∫⁻ t in Ioi 0, ∑ y : FinChain.Transient (jointEnd n),
        ENNReal.ofReal (transientFlow R (jointEnd n) (cumIntensity ν t) x y) := by
  intro R x
  rw [mean_before_jointEnd hn ρ hρ hν heightReward (fun L hL => by simp [heightReward, hL])]
  apply setLIntegral_congr_fun measurableSet_Ioi
  intro t _
  exact Finset.sum_congr rfl fun y _ => by simp [heightReward, y.property, R, x]

/-- Source: spence_kamm_song2016, Thm. 2.1, p. 3. -/
theorem mean_joint_length {n : ℕ} (hn : 2 ≤ n) (ρ : ℝ) (hρ : 0 ≤ ρ)
    {ν : ℝ → ℝ} (hν : IsSizeFunction ν) :
    let R := trimmedChain n ρ hρ
    let x := sampleStart n hn
    lintegral (R.jumpHoldLaw x.1) (R.timeChangedCost (blockCalendarClock ν) lengthReward) =
      ∫⁻ t in Ioi 0, ∑ y : FinChain.Transient (jointEnd n),
        (y.1.val.card : ℝ≥0∞) *
          ENNReal.ofReal (transientFlow R (jointEnd n) (cumIntensity ν t) x y) := by
  apply mean_before_jointEnd hn ρ hρ hν lengthReward
  intro L hL
  have hEq : L = emptyState n := mem_singleton.mp hL
  simp [hEq, lengthReward, emptyState]

def locusCarriers {n : ℕ} (left : Bool) (L : Sts n) : Finset (Lin n) :=
  if left then carA L.val else carB L.val

noncomputable def locusReward {n : ℕ} (left countLength : Bool) (L : Sts n) : ℝ≥0∞ :=
  if countLength then (locusCarriers left L).card
  else if (locusCarriers left L).Nonempty then 1 else 0

theorem mean_locus_cost {n : ℕ} (hn : 2 ≤ n) (ρ : ℝ) (hρ : 0 ≤ ρ)
    {ν : ℝ → ℝ} (hν : IsSizeFunction ν) (left countLength : Bool) :
    let R := trimmedChain n ρ hρ
    let x := sampleStart n hn
    let r := locusReward left countLength
    lintegral (R.jumpHoldLaw x.1) (R.timeChangedCost (blockCalendarClock ν) r) =
      ∫⁻ t in Ioi 0, ∑ y : FinChain.Transient (jointEnd n),
        r y.1 * ENNReal.ofReal (transientFlow R (jointEnd n) (cumIntensity ν t) x y) := by
  apply mean_before_jointEnd hn ρ hρ hν
  intro L hL
  have hEq : L = emptyState n := mem_singleton.mp hL
  cases left <;> cases countLength <;>
    simp [hEq, locusReward, locusCarriers, carA, carB, emptyState]

end Rhone.Coalescent.TwoLocusCalendarTreeMoments
