/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.LinkedSelection.RosterGenealogy

/-! # Neutral pair ancestry conditional on the selected count history -/

@[expose] public section

namespace Rhone.MarkovChain.TwoTypeAugmented

open MeasureTheory ProbabilityTheory Finset TwoTypeCapture
open scoped ENNReal

theorem integral_cond_finite_partition {Ω C : Type*} [Fintype Ω] [Fintype C] [MeasurableSpace Ω]
    [MeasurableSpace C] [MeasurableSingletonClass Ω] [MeasurableSingletonClass C]
    (μ : Measure Ω) [IsFiniteMeasure μ] (g : Ω → C) (S : Set C) (f : Ω → ℝ) (v : ℝ)
    (hpos : μ (g ⁻¹' S) ≠ 0)
    (hf : ∀ c ∈ S, μ (g ⁻¹' {c}) ≠ 0 → (∫ z, f z ∂(cond μ (g ⁻¹' {c}))) = v) :
    (∫ z, f z ∂(cond μ (g ⁻¹' S))) = v := by
  classical
  let ν := cond μ (g ⁻¹' S)
  let : IsProbabilityMeasure ν := cond_isProbabilityMeasure hpos
  let A (c : C) := g ⁻¹' {c}
  have hg := measurable_of_countable g
  have hS := hg (MeasurableSet.of_discrete (s := S))
  have hA (c : C) : MeasurableSet (A c) := hg (measurableSet_singleton c)
  have htotal := sum_meas_smul_cond_fiber hg ν
  have decomp (F : Ω → ℝ) : (∫ z, F z ∂ν) = ∑ c, (ν (A c)).toReal * ∫ z, F z ∂(cond ν (A c)) := by
    conv_lhs => rw [← htotal]
    have hi (c : C) : Integrable F (ν (A c) • cond ν (A c)) := by
      let : IsFiniteMeasure (ν (A c) • cond ν (A c)) := Measure.smul_finite _ (measure_ne_top _ _)
      exact Integrable.of_finite
    rw [integral_finsetSum_measure (fun c _ => hi c)]
    simp only [integral_smul_measure,smul_eq_mul,A]
  change (∫ z, f z ∂ν) = v
  calc
    _ = ∫ _, v ∂ν := by
      rw [decomp,decomp]
      apply sum_congr rfl
      intro c _
      by_cases hv : ν (A c) = 0
      · simp [hv]
      have hnon := ne_of_gt (inter_pos_of_cond_ne_zero hS (show cond μ (g ⁻¹' S) (A c) ≠ 0 from hv))
      have hc : c ∈ S := by
        by_contra hn
        have : (g ⁻¹' S) ∩ A c = ∅ := by
          ext z
          simp [A]
          exact fun h h' => hn (h' ▸ h)
        simp [this] at hnon
      have hinter : (g ⁻¹' S) ∩ A c = A c := Set.inter_eq_right.mpr (fun z hz => by
        have hz' : g z = c := hz
        simpa [hz'] using hc)
      rw [hinter] at hnon
      have hnu : cond ν (A c) = cond μ (A c) :=
        (cond_cond_eq_cond_inter hS (hA c) μ).trans (congrArg (cond μ) hinter)
      let : IsProbabilityMeasure (cond μ (A c)) := cond_isProbabilityMeasure hnon
      simp [hnu,hf c hc hnon,A]
    _ = v := by simp

variable {N m : ℕ}

def extendSelectedRoster (x₀ : Fin N → Bool) (y : Fin m → Fin N → Bool) : ℕ → Fin N → Bool
  | 0 => x₀
  | k+1 => if hk : k < m then y ⟨k,hk⟩ else x₀

theorem extendSelectedRoster_succ (x₀ : Fin N → Bool) (y : Fin m → Fin N → Bool) (k : Fin m) :
    extendSelectedRoster x₀ y (k.val+1) = y k := by simp [extendSelectedRoster,k.isLt]

def wordRosters (z : Fin m → (Fin N → Fin N) × (Fin N → Bool)) : Fin m → Fin N → Bool :=
  fun t => (z t).2

theorem roster_fiber (x₀ : Fin N → Bool) (y : Fin m → Fin N → Bool) :
    wordRosters ⁻¹' {y} = fullRosterEvent (extendSelectedRoster x₀ y) m := by
  ext z
  change (wordRosters z = y) ↔ ∀ t, (z t).2 = extendSelectedRoster x₀ y (t.val+1)
  simp only [extendSelectedRoster_succ]
  exact ⟨fun h => congrFun h, fun h => funext h⟩

def countAndTerminalRoster (x : ℕ → Fin N → Bool) (a b : Fin N) :
    Set (Fin m → Fin N → Bool) :=
  {y | (∀ k ≤ m, twoTypeRosterCount (extendSelectedRoster (x 0) y k) = twoTypeRosterCount (x k)) ∧
    typedPair (extendSelectedRoster (x 0) y m) a b = typedPair (x m) a b}

variable (hN : 0 < N) (x : ℕ → Fin N → Bool) (w : ℕ → ℝ) (hw : ∀ k, 0 < w k) (r : ℕ → unitInterval)

theorem selectedLinkedWord_probability (x₀ : Fin N → Bool) (m : ℕ) :
    IsProbabilityMeasure (selectedLinkedWord hN w hw r x₀ m) := by
  let (t : Fin m) (y : Fin N → Bool) : IsProbabilityMeasure (physicalLinkedChild hN (w t) (hw t) (r t) y) :=
    recombiningChild_probability _ _ _
  exact layeredPairWordLaw_isProbabilityMeasure _ _

theorem fullRosterEvent_positive (m : ℕ)
    (hj : ∀ k < m, 0 < twoTypeRosterCount (x k)) (hk : ∀ k < m, twoTypeRosterCount (x k) < N) :
    selectedLinkedWord hN w hw r (x 0) m (fullRosterEvent x m) ≠ 0 := by
  intro hzero
  have he := selectedWord_conditional_parents hN x w hw r m hj hk
  let (t : Fin m) (i : Fin N) : IsProbabilityMeasure (rosterParentRow hN x w hw r t i) :=
    rosterParentRow_prob _ _ _ _ _ t i (hj t t.isLt) (hk t t.isLt)
  rw [cond_eq_zero_of_meas_eq_zero hzero,Measure.map_zero] at he
  have hm := congrArg (fun μ : Measure (Fin m → Fin N → Fin N) => μ Set.univ) he
  simp at hm

theorem countAndTerminal_positive (m : ℕ) (a b : Fin N)
    (hj : ∀ k < m, 0 < twoTypeRosterCount (x k)) (hk : ∀ k < m, twoTypeRosterCount (x k) < N) :
    selectedLinkedWord hN w hw r (x 0) m (wordRosters ⁻¹' countAndTerminalRoster x a b) ≠ 0 := by
  apply ne_of_gt
  apply (lt_of_lt_of_le (pos_iff_ne_zero.mpr (fullRosterEvent_positive hN x w hw r m hj hk)))
  apply measure_mono
  intro z hz
  have he (k : ℕ) (hle : k ≤ m) : extendSelectedRoster (x 0) (wordRosters z) k = x k := by
    cases k with
    | zero => rfl
    | succ k => exact (extendSelectedRoster_succ _ _ ⟨k,by omega⟩).trans (hz ⟨k,by omega⟩)
  exact ⟨fun k h => congrArg twoTypeRosterCount (he k h),congrArg (fun y => typedPair y a b) (he m le_rfl)⟩

theorem actual_selected_count_genealogy (H : LinkedPairState → ℝ) (m : ℕ) (a b : Fin N)
    (hj : ∀ k < m, 0 < twoTypeRosterCount (x k)) (hk : ∀ k < m, twoTypeRosterCount (x k) < N)
    :
    (∫ z, H (actualTrace (extendSelectedRoster (x 0) (wordRosters z)) m (fun t => (z t).1) a b)
      ∂(cond (selectedLinkedWord hN w hw r (x 0) m) (wordRosters ⁻¹' countAndTerminalRoster x a b))) =
      rosterWordRead hN x w hw r H m (typedPair (x m) a b) := by
  let : IsProbabilityMeasure (selectedLinkedWord hN w hw r (x 0) m) := selectedLinkedWord_probability hN w hw r _ _
  apply integral_cond_finite_partition _ wordRosters (countAndTerminalRoster x a b) _ _
    (countAndTerminal_positive hN x w hw r m a b hj hk)
  intro y hy _
  obtain ⟨hcount,hpair⟩ := hy
  let u := extendSelectedRoster (x 0) y
  have hcounts (k : ℕ) (h : k < m) : twoTypeRosterCount (u k) = twoTypeRosterCount (x k) := hcount k h.le
  have h := actual_selected_roster_genealogy hN u w hw r H m
    (fun k h => (hcounts k h).symm ▸ hj k h) (fun k h => (hcounts k h).symm ▸ hk k h) a b
  rw [rosterWordRead_count_congr hN u w hw r x H m hcounts,hpair] at h
  rw [← h,← roster_fiber]
  apply integral_congr_ae
  apply ae_cond_of_forall_mem (MeasurableSet.of_discrete)
  intro z hz
  change wordRosters z = y at hz
  dsimp only
  rw [hz]

theorem rosterWordRead_fitness_invariant (v : ℕ → ℝ) (hv : ∀ k, 0 < v k)
    (H : LinkedPairState → ℝ) (m : ℕ) (hj : ∀ k < m, 0 < twoTypeRosterCount (x k))
    (hk : ∀ k < m, twoTypeRosterCount (x k) < N) :
    rosterWordRead hN x w hw r H m = rosterWordRead hN x v hv r H m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have he := ih (fun k h => hj k (Nat.lt_succ_of_lt h)) (fun k h => hk k (Nat.lt_succ_of_lt h))
    have ha := hj m (Nat.lt_succ_self m)
    have hb := hk m (Nat.lt_succ_self m)
    funext z
    rcases z with ⟨a,b⟩ | a
    · simp only [rosterWordRead,he]
      rw [linkedPairExpectation_eq _ _ _ _ _ _ _ _ ha hb,linkedPairExpectation_eq _ _ _ _ _ _ _ _ ha hb]
    · rfl

end Rhone.MarkovChain.TwoTypeAugmented
