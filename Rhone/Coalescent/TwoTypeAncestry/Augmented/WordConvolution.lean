/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.TwoTypeAncestry.Augmented.WordRun
public import Rhone.Coalescent.TwoTypeAncestry.Augmented.WordConditional
public import Rhone.MarkovChain.PerronFrobenius.IndependentFiniteRow

/-! # The typed parent table has the candidate law on a fixed count excursion -/

@[expose] public section

namespace Rhone.MarkovChain.TwoTypeAugmented

open Finset MeasureTheory Rhone.Coalescent TwoTypeCapture TwoTypeLineageState

variable {m b N : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
  (hN : 0 < N) (w ρ ε : ℝ) (hw : 0 ≤ w)
  (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) (hε : ε ∈ Set.Icc (0 : ℝ) 1)
  (j : Fin (m + 1) → Fin (N + 1)) (hj₀ : ∀ t, 0 < (j t).val) (hjN : ∀ t, (j t).val < N)

noncomputable def positiveRowMeasure (b : ℕ) (t : Fin (m + 1)) :
    Measure (Fin b → Draw (N - (j t).val) (j t).val × Draw (N - (j t).val) (j t).val) :=
  oneRowTableLaw (Nat.sub_pos_of_lt (hjN t)) (hj₀ t)
    (posteriorHigh (j t) hw hρ hε false) (posteriorHigh (j t) hw hρ hε true)

instance (t : Fin (m + 1)) : IsProbabilityMeasure
    (positiveRowMeasure w ρ ε hw hρ hε j hj₀ hjN b t) := by
  unfold positiveRowMeasure oneRowTableLaw
  infer_instance

variable (π : Finpartition (univ : Finset α)) (e : {B // B ∈ π.parts} ≃ Fin b) (hb : b ≤ N)

private theorem stateOfRetained_cast {k k' : Fin (N + 1)} (hk : k = k')
    (u : Fin b → ParentId k) :
    stateOfRetained (quiet π) e k'
      (cast (congrArg (fun z => Fin b → ParentId z) hk) u) =
      stateOfRetained (quiet π) e k u := by
  subst k'
  rfl

theorem retainedPrefix_mass (t : ℕ) (ht : t ≤ m + 1) (y : TwoTypeLineageState N α) :
    (Measure.pi (positiveRowMeasure w ρ ε hw hρ hε j hj₀ hjN b)).real
      {r | stateOfRetained (quiet π) e (countAt j t) (retainedPrefix j hb r t) = y} =
    FinChain.countPrefixMass (conditionalKernel hN w ρ ε hw hρ hε)
      (countAt j) (quiet π) t y := by
  classical
  let κ := positiveRowMeasure w ρ ε hw hρ hε j hj₀ hjN b
  induction t generalizing y with
  | zero =>
    unfold retainedPrefix
    change (Measure.pi κ).real
      {r : PositiveRows j b | stateOfRetained (quiet π) e 0 (initialRetained hb) = y} = _
    rw [stateOfRetained_initial, FinChain.countPrefixMass]
    change (Measure.pi κ).real _ = if quiet (N := N) π = y then 1 else 0
    by_cases h : quiet (N := N) π = y
    · rw [ite_eq_left h, show {r : PositiveRows j b | quiet (N := N) π = y} = Set.univ by
        ext r; exact iff_true_intro h, probReal_univ]
    · rw [ite_eq_right h, show {r : PositiveRows j b | quiet (N := N) π = y} = ∅ by
        ext r; exact iff_false_intro h, measureReal_empty]
  | succ t ih =>
    have hlt : t < m + 1 := ht
    let i : Fin (m + 1) := ⟨t, hlt⟩
    let μ := Measure.pi κ
    let prev (r : PositiveRows j b) := retainedPrefix j hb r t
    let obs := stateOfRetained (quiet (N := N) π) e (countAt j t)
    let next (u : Fin b → ParentId (countAt j t))
        (d : Fin b → Draw (N - (j i).val) (j i).val × Draw (N - (j i).val) (j i).val) :=
      stateOfRetained (quiet π) e (j i) (retainedAdvance (countAt j t) (j i) u d)
    have hz : countAt j (t + 1) = j i := by simp [countAt, hlt, i]
    have hstate : {r | stateOfRetained (quiet π) e (countAt j (t + 1))
        (retainedPrefix j hb r (t + 1)) = y} = {r | next (prev r) (r i) = y} := by
      ext r
      change stateOfRetained (quiet π) e (countAt j (t + 1))
        (retainedPrefix j hb r (t + 1)) = y ↔ next (prev r) (r i) = y
      rw [retainedPrefix, dite_eq_left hlt]
      exact Iff.of_eq (congrArg (· = y) (stateOfRetained_cast π e hz.symm _))
    rw [hstate]
    have hignore : ∀ a c : PositiveRows j b,
        (∀ k, k ≠ i → a k = c k) → prev a = prev c := by
      intro a c hx
      apply retainedPrefix_agree
      intro k hk
      exact hx _ fun h => (Nat.ne_of_lt hk) (congrArg Fin.val h)
    rw [measureReal_pi_fresh_row κ i prev next y hignore]
    have hnext (u : Fin b → ParentId (countAt j t)) :
        (κ i).real {d | next u d = y} =
          conditionalKernel hN w ρ ε hw hρ hε (j i) (obs u) y := by
      change (κ i).real (next u ⁻¹' {y}) = _
      rw [← map_measureReal_apply (measurable_of_countable (next u)) (measurableSet_singleton y)]
      exact congrArg (fun ν => ν.real {y})
        (retainedAdvance_map_conditionalRow (quiet π) e hN (countAt j t) (j i)
          (hj₀ i) (hjN i) w ρ ε hw hρ hε u)
    simp_rw [hnext]
    rw [sum_latent_state_step μ prev obs
      (fun s => conditionalKernel hN w ρ ε hw hρ hε (j i) s y), FinChain.countPrefixMass, hz]
    exact sum_congr rfl fun s _ => congrArg (fun p => p * _) (ih (Nat.le_of_lt ht) s)

theorem retainedFinal_mass (y : TwoTypeLineageState N α) :
    ((Measure.pi (positiveRowMeasure w ρ ε hw hρ hε j hj₀ hjN b)).prod
      (Measure.pi (fun _ : Fin b => uniformParent N hN))).real
      {d | stateOfRetained (quiet π) e 0
        (retainedFinal (countAt j (m + 1)) (retainedPrefix j hb d.1 (m + 1)) d.2) = y} =
    FinChain.countPrefixMass (conditionalKernel hN w ρ ε hw hρ hε) (countAt j) (quiet π)
      (m + 2) y := by
  classical
  let R := Measure.pi (positiveRowMeasure w ρ ε hw hρ hε j hj₀ hjN b)
  let Q := Measure.pi (fun _ : Fin b => uniformParent N hN)
  let k := countAt j (m + 1)
  let prev (r : PositiveRows j b) := retainedPrefix j hb r (m + 1)
  let obs := stateOfRetained (quiet (N := N) π) e k
  let next (u : Fin b → ParentId k) (q : Fin b → Fin N) :=
    stateOfRetained (quiet π) e 0 (retainedFinal k u q)
  change (R.prod Q).real {d | next (prev d.1) d.2 = y} = _
  rw [measureReal_prod_state_step R Q prev next y]
  have hnext (u : Fin b → ParentId k) :
      Q.real {d | next u d = y} = conditionalKernel hN w ρ ε hw hρ hε 0 (obs u) y := by
    change Q.real (next u ⁻¹' {y}) = _
    rw [← map_measureReal_apply (measurable_of_countable (next u)) (measurableSet_singleton y)]
    exact congrArg (fun ν => ν.real {y})
      (retainedFinal_map_conditionalRow hN (quiet π) e k u w ρ ε hw hρ hε)
  simp_rw [hnext]
  have hz : countAt j (m + 2) = 0 := by simp [countAt]
  rw [sum_latent_state_step R prev obs
    (fun s => conditionalKernel hN w ρ ε hw hρ hε 0 s y), FinChain.countPrefixMass, hz]
  exact sum_congr rfl fun s _ =>
    congrArg (fun p => p * _)
      (retainedPrefix_mass hN w ρ ε hw hρ hε j hj₀ hjN π e hb _ le_rfl s)

end Rhone.MarkovChain.TwoTypeAugmented
