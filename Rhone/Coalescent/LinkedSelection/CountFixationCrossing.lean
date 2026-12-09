/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.LinkedSelection.PedigreeSufficiency

/-! # Conditional pair ancestry on count histories that cross fixation -/

@[expose] public section
namespace Rhone.MarkovChain.TwoTypeAugmented
open MeasureTheory ProbabilityTheory Finset Set TwoTypeCapture
open scoped ENNReal
variable {N : ℕ}

private theorem donorMix_self {A : Type*} [MeasurableSpace A] (r : unitInterval) (μ : Measure A) :
    donorMix r μ μ=μ := by
  rw [donorMix,← add_smul,← ENNReal.ofReal_add (sub_nonneg.mpr r.property.2) r.property.1]
  simp

theorem physical_fixed_posterior_uniform (hN : 0<N) (b : Bool) (w : ℝ) (hw : 0<w) (r : unitInterval) :
    (cond (physicalLinkedChild hN w hw r (fun _ => b)) (Prod.snd ⁻¹' {b})).map Prod.fst =
      uniformParent N hN := by
  let μ := (uniformParent N hN).prod (Measure.dirac b)
  let A : Set (Fin N × Bool) := Prod.snd ⁻¹' {b}
  have hm : μ A = 1 := by
    rw [show μ A=μ.map Prod.snd {b} from (Measure.map_apply measurable_snd (measurableSet_singleton b)).symm]
    simp [μ,Measure.map_snd_prod]
  have ha : ∀ᵐ p ∂μ, p∈A := (prob_compl_eq_zero_iff (MeasurableSet.of_discrete (s:=A))).2 hm
  rw [physicalLinkedChild_fixed]
  change (cond μ A).map Prod.fst=_
  rw [ProbabilityTheory.cond,hm,Measure.restrict_eq_self_of_ae_mem ha]
  simp [μ,Measure.map_fst_prod]

theorem supported_linked_posterior_eq_count (hN : 0<N) (x y : Fin N → Bool) (w : ℝ) (hw : 0<w)
    (r : unitInterval) (h : supportedRosterStep x y) (i : Fin N) :
    (cond (physicalLinkedChild hN w hw r x) (Prod.snd ⁻¹' {y i})).map Prod.fst =
      (linkedNeutralParent hN w hw (twoTypeRosterCountIndex x) r (rosterShare hN x) (y i)).map (rosterEnumeration x rfl) := by
  rcases h with ⟨hj,hk⟩ | ⟨b,rfl,rfl⟩
  · exact physical_linked_posterior_eq_count hN x w hw r _ hj hk
  · rw [physical_fixed_posterior_uniform]
    let x := fun _ : Fin N => b
    let j := twoTypeRosterCountIndex x
    have hj : j.val=0 ∨ j.val=N := by
      change twoTypeRosterCount (fun _ : Fin N => b)=0 ∨ twoTypeRosterCount (fun _ : Fin N => b)=N
      cases b <;> simp [twoTypeRosterCount]
    let P := blockParentMeasure hN j w 1 0 hw.le (by simp) (by simp)
    have hp (c : Bool) : P c=P false := by
      rcases hj with h0 | h1
      · simp [P,blockParentMeasure,h0]
      · simp [P,blockParentMeasure,h1]
    have he : linkedNeutralParent hN w hw j r (rosterShare hN x) b=P false := by
      change donorMix r (P b) (donorMix (rosterShare hN x) (P false) (P true))=P false
      rw [hp b,hp true,donorMix_self,donorMix_self]
    exact ((congrArg (fun ν : Measure (ParentId j) => ν.map (rosterEnumeration x rfl)) he).trans
      (boundary_parent_uniform hN w hw j hj (rosterEnumeration x rfl))).symm

theorem actual_supported_roster_genealogy (hN : 0<N) (x : ℕ → Fin N → Bool) (w : ℕ → ℝ)
    (hw : ∀ k,0<w k) (r : ℕ → unitInterval) (H : LinkedPairState → ℝ) (m : ℕ)
    (hs : ∀ k<m, supportedRosterStep (x k) (x (k+1))) (a b : Fin N) :
    (∫ z, H (actualTrace x m (fun t => (z t).1) a b)
      ∂(cond (selectedLinkedWord hN w hw r (x 0) m) (fullRosterEvent x m))) =
      rosterWordRead hN x w hw r H m (typedPair (x m) a b) := by
  have h := roster_trace_integral_of_rows hN x w hw r H m
    (fun k hk i => supported_linked_posterior_eq_count hN (x k) (x (k+1)) (w k) (hw k) (r k) (hs k hk) i) a b
  rw [← selectedWord_supported_parents hN x w hw r m hs,
    integral_map (measurable_of_countable _).aemeasurable (measurable_of_countable _).aestronglyMeasurable] at h
  exact h

theorem actual_supported_count_genealogy (hN : 0<N) (x : ℕ → Fin N → Bool) (w : ℕ → ℝ)
    (hw : ∀ k,0<w k) (r : ℕ → unitInterval) (H : LinkedPairState → ℝ) (m : ℕ)
    (hs : ∀ k<m, supportedRosterStep (x k) (x (k+1))) (a b : Fin N) :
    (∫ z, H (actualTrace (extendSelectedRoster (x 0) (wordRosters z)) m (fun t => (z t).1) a b)
      ∂(cond (selectedLinkedWord hN w hw r (x 0) m) (wordRosters ⁻¹' countAndTerminalRoster x a b))) =
      rosterWordRead hN x w hw r H m (typedPair (x m) a b) := by
  let μ := selectedLinkedWord hN w hw r (x 0) m
  let : IsProbabilityMeasure μ := selectedLinkedWord_probability hN w hw r _ _
  have hpos : μ (wordRosters ⁻¹' countAndTerminalRoster x a b) ≠ 0 := by
    apply ne_of_gt
    apply lt_of_lt_of_le (pos_iff_ne_zero.mpr (supportedRoster_positive hN x w hw r m hs))
    apply measure_mono
    intro z hz
    have he (k : ℕ) (hk : k≤m) : extendSelectedRoster (x 0) (wordRosters z) k=x k := by
      cases k with
      | zero => rfl
      | succ k => exact (extendSelectedRoster_succ _ _ ⟨k,by omega⟩).trans (hz ⟨k,by omega⟩)
    exact ⟨fun k hk => congrArg twoTypeRosterCount (he k hk),congrArg (fun y => typedPair y a b) (he m le_rfl)⟩
  apply integral_cond_finite_partition μ wordRosters (countAndTerminalRoster x a b) _ _ hpos
  intro y hy _
  obtain ⟨hc,hpair⟩ := hy
  let u := extendSelectedRoster (x 0) y
  have hu (k : ℕ) (hk : k<m) : supportedRosterStep (u k) (u (k+1)) :=
    supportedRosterStep_of_counts (hs k hk) (hc k hk.le) (hc (k+1) hk)
  have he := actual_supported_roster_genealogy hN u w hw r H m hu a b
  rw [rosterWordRead_count_congr hN u w hw r x H m (fun k hk => hc k hk.le),hpair] at he
  rw [← he,← roster_fiber]
  apply integral_congr_ae
  apply ae_cond_of_forall_mem MeasurableSet.of_discrete
  intro z hz
  change wordRosters z=y at hz
  dsimp only
  rw [hz]

end Rhone.MarkovChain.TwoTypeAugmented
