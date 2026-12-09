/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.LinkedSelection.PairEpoch
public import Rhone.Statistics.Identifiability.TimeOrderedDuhamel

/-!
# Two linked neutral lineages in a prescribed continuous selected background

Source: barton_etheridge_sturm2004, Section 3. -/

@[expose] public section

namespace Rhone.Statistics.LinkedNeutralBackgroundFlow

open Finset Set Filter Topology MeasureTheory Rhone.MarkovChain Rhone.MarkovChain.TwoTypeAugmented
  Rhone.Statistics.Identifiability
open scoped Matrix.Norms.Operator

structure Background where
  frequency : ℝ → ℝ
  recombination : ℝ → ℝ
  frequency_continuous : Continuous frequency
  recombination_continuous : Continuous recombination
  frequency_pos : ∀ t, 0 < frequency t
  frequency_lt_one : ∀ t, frequency t < 1
  recombination_nonneg : ∀ t, 0 ≤ recombination t

namespace Background

noncomputable def generator (B : Background) (t : ℝ) : Matrix LinkedPairState LinkedPairState ℝ :=
  linkedPairQ (B.recombination t) (B.frequency t)

theorem generator_continuous (B : Background) (i j : LinkedPairState) :
    Continuous (fun t => B.generator t i j) := by
  rcases i with ⟨b,c⟩ | a
  · have h1 := B.frequency_continuous
    have h2 := B.recombination_continuous
    have h3 (t : ℝ) : B.frequency t ≠ 0 := (B.frequency_pos t).ne'
    have h4 (t : ℝ) : 1-B.frequency t ≠ 0 := sub_ne_zero.mpr (B.frequency_lt_one t).ne'
    cases b <;> cases c <;> simp [generator,linkedPairQ,backgroundGenerator,oppositeShare] <;> fun_prop (disch := assumption)
  · exact continuous_const

theorem generator_offdiag_nonneg (B : Background) (t : ℝ) (i j : LinkedPairState) (h : i ≠ j) :
    0 ≤ B.generator t i j := (linkedPairRate _ _ (B.recombination_nonneg t)
      (B.frequency_pos t) (B.frequency_lt_one t)).off_diag_nonneg i j h

theorem generator_row_sum (B : Background) (t : ℝ) (i : LinkedPairState) : ∑ j, B.generator t i j = 0 :=
  (linkedPairRate _ _ (B.recombination_nonneg t) (B.frequency_pos t) (B.frequency_lt_one t)).row_sum i

noncomputable def transition (B : Background) (s t : ℝ) : Matrix LinkedPairState LinkedPairState ℝ :=
  inhomogeneousTransition B.generator s t

noncomputable def intervalChain (B : Background) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    FinChain LinkedPairState where
  P := B.transition s t
  nonneg := inhomogeneousTransition_nonneg _ B.generator_continuous (fun u _ => B.generator_offdiag_nonneg u) hs hst
  row_sum := inhomogeneousTransition_row_sum_eq_one _ B.generator_continuous (fun u _ => B.generator_row_sum u) hs hst

theorem transition_self (B : Background) (s : ℝ) : B.transition s s = 1 :=
  inhomogeneousTransition_self _ B.generator_continuous s

theorem transition_compose (B : Background) (s u t : ℝ) :
    B.transition s t = B.transition s u * B.transition u t :=
  inhomogeneousTransition_cocycle _ B.generator_continuous s u t

theorem transition_forward (B : Background) (s t : ℝ) (i j : LinkedPairState) :
    HasDerivAt (fun u => B.transition s u i j) ((B.transition s t * B.generator t) i j) t :=
  inhomogeneousTransition_hasDerivAt_right _ B.generator_continuous s t i j

theorem transition_stability (A B : Background) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    ‖A.transition s t - B.transition s t‖ ≤ ∫ u in s..t, ‖A.generator u - B.generator u‖ :=
  inhomogeneousTransition_norm_sub_le_integral_of_subgenerator _ _ A.generator_continuous
    B.generator_continuous (fun u _ => A.generator_offdiag_nonneg u) (fun u _ i => (A.generator_row_sum u i).le)
    (fun u _ => B.generator_offdiag_nonneg u) (fun u _ i => (B.generator_row_sum u i).le) hs hst

theorem short_time_rates (B : Background) (s : ℝ) :
    let HH : LinkedPairState := .inl (true,true)
    HasDerivAt (fun t => B.transition s t HH (.inr true)) (1/B.frequency s) s ∧
    HasDerivAt (fun t => B.transition s t HH (.inl (false,true)))
      (B.recombination s * (1-B.frequency s)) s := by
  dsimp only
  constructor
  · simpa [B.transition_self, generator,linkedPairQ,backgroundGenerator,oppositeShare,pairAtom] using
      B.transition_forward s s (.inl (true,true)) (.inr true)
  · simpa [B.transition_self, generator,linkedPairQ,backgroundGenerator,oppositeShare,pairAtom] using
      B.transition_forward s s (.inl (true,true)) (.inl (false,true))

theorem identify_frequency_and_recombination (A B : Background) (s : ℝ)
    (hmerge : ∀ t ∈ Ici s, A.transition s t (.inl (true,true)) (.inr true) =
      B.transition s t (.inl (true,true)) (.inr true))
    (hswitch : ∀ t ∈ Ici s, A.transition s t (.inl (true,true)) (.inl (false,true)) =
      B.transition s t (.inl (true,true)) (.inl (false,true))) :
    A.frequency s = B.frequency s ∧ A.recombination s = B.recombination s := by
  have eq1 := ((A.short_time_rates s).1.hasDerivWithinAt (s := Ici s)).congr
    (fun t ht => (hmerge t ht).symm) (hmerge s le_rfl).symm
  have eq2 := ((A.short_time_rates s).2.hasDerivWithinAt (s := Ici s)).congr
    (fun t ht => (hswitch t ht).symm) (hswitch s le_rfl).symm
  have h1 := (eq1.derivWithin (uniqueDiffWithinAt_Ici s)).symm.trans
    ((B.short_time_rates s).1.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici s))
  have h2 := (eq2.derivWithin (uniqueDiffWithinAt_Ici s)).symm.trans
    ((B.short_time_rates s).2.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici s))
  have hf : A.frequency s = B.frequency s := by simpa using h1
  rw [hf] at h2
  exact ⟨hf, mul_right_cancel₀ (sub_ne_zero.mpr (B.frequency_lt_one s).ne') h2⟩

theorem low_merger_derivative (B : Background) (s : ℝ) :
    HasDerivAt (fun t => B.transition s t (.inl (false,false)) (.inr false)) (1/(1-B.frequency s)) s := by
  simpa [B.transition_self, generator,linkedPairQ,backgroundGenerator,oppositeShare,pairAtom] using
    B.transition_forward s s (.inl (false,false)) (.inr false)

noncomputable def observed (B : Background) (s κ h : ℝ) := B.transition s (s+κ*h)

theorem observed_rates (B : Background) (s κ : ℝ) :
    HasDerivAt (fun h => B.observed s κ h (.inl (true,true)) (.inr true)) (κ/B.frequency s) 0 ∧
    HasDerivAt (fun h => B.observed s κ h (.inl (false,false)) (.inr false)) (κ/(1-B.frequency s)) 0 ∧
    HasDerivAt (fun h => B.observed s κ h (.inl (true,true)) (.inl (false,true)))
      (κ * B.recombination s * (1-B.frequency s)) 0 := by
  have hh : HasDerivAt (fun h : ℝ => s + κ*h) κ 0 := by
    simpa only [Pi.add_def, id_eq, mul_one, zero_add] using
      (hasDerivAt_const (0 : ℝ) s).add ((hasDerivAt_id (0 : ℝ)).const_mul κ)
  obtain ⟨ha,hc⟩ := B.short_time_rates s
  have hb := B.low_merger_derivative s
  have a := (show HasDerivAt _ _ (s+κ*0) by simpa using ha).comp 0 hh
  have b := (show HasDerivAt _ _ (s+κ*0) by simpa using hb).comp 0 hh
  have c := (show HasDerivAt _ _ (s+κ*0) by simpa using hc).comp 0 hh
  exact ⟨by simpa [observed,Function.comp_def,div_eq_mul_inv,mul_comm] using a,
    by simpa [observed,Function.comp_def,div_eq_mul_inv,mul_comm] using b,
    by simpa [observed,Function.comp_def,mul_assoc,mul_left_comm,mul_comm] using c⟩

theorem recover_clock_frequency_recombination (B : Background) (s κ : ℝ) (hκ : 0 < κ) :
    let a := κ / B.frequency s
    let b := κ / (1 - B.frequency s)
    let c := κ * B.recombination s * (1 - B.frequency s)
    B.frequency s = b / (a+b) ∧ κ = a*b / (a+b) ∧ B.recombination s = c / (κ*(1-B.frequency s)) := by
  dsimp only
  have hx := B.frequency_pos s
  have hy := sub_pos.mpr (B.frequency_lt_one s)
  have hab := add_pos (div_pos hκ hx) (div_pos hκ hy)
  constructor
  · apply (eq_div_iff hab.ne').2
    field_simp
    ring
  constructor
  · apply (eq_div_iff hab.ne').2
    field_simp
    ring
  · apply (eq_div_iff (mul_pos hκ hy).ne').2
    ring

theorem two_high_start_rates_confounded :
    let slopes (κ x ρ : ℝ) := (κ/x, κ*ρ*(1-x))
    slopes 1 (1/2) 1 = slopes (1/2) (1/4) (4/3) ∧
      (1:ℝ)/(1-1/2) ≠ (1/2:ℝ)/(1-1/4) := by
  norm_num

end Background

end Rhone.Statistics.LinkedNeutralBackgroundFlow
