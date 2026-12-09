/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.LinkedSelection.CountFixationCrossing
public import Rhone.Coalescent.LinkedSelection.PhasedParentCensus

/-! # Exact pair survival conditional on a selected path with complete linkage -/

@[expose] public section
namespace Rhone.MarkovChain.TwoTypeAugmented
open MeasureTheory ProbabilityTheory Finset Set TwoTypeCapture
open scoped ENNReal
variable {N : ℕ}

theorem lineage_background_present (x : ℕ → Fin N → Bool) (b : Bool) (m : ℕ)
    (hs : ∀ k<m, supportedRosterStep (x k) (x (k+1))) (hb : ∃ i, x m i=b) :
    ∀ k≤m, ∃ i, x k i=b := by
  induction m with
  | zero =>
    intro k hk
    obtain rfl : k=0 := Nat.le_zero.mp hk
    exact hb
  | succ m ih =>
    have prev : ∃ i, x m i=b := by
      rcases hs m (Nat.lt_succ_self m) with ⟨hp,hq⟩ | ⟨c,h0,h1⟩
      · cases b with
        | false =>
          have hpos : 0<Fintype.card {i // x m i=false} := by rw [lowRosterCount]; omega
          obtain ⟨i,hi⟩ := Fintype.card_pos_iff.mp hpos
          exact ⟨i,hi⟩
        | true =>
          obtain ⟨i,hi⟩ := Fintype.card_pos_iff.mp hp
          exact ⟨i,hi⟩
      · obtain ⟨i,hi⟩ := hb
        exact ⟨i,by simpa [h0,h1] using hi⟩
    intro k hk
    rcases Nat.lt_or_eq_of_le hk with hl | rfl
    · exact ih (fun j hj => hs j (Nat.lt_succ_of_lt hj)) prev k (by omega)
    · exact hb

private theorem fixed_distinct_action (hN : 0<N) (w : ℝ) (hw : 0<w) (r : unitInterval)
    (b : Bool) (f : Bool → Bool → ℝ) :
    let x := fun _ : Fin N => b
    linkedPairExpectation hN w hw (twoTypeRosterCountIndex x) r (rosterShare hN x) b b f (fun _ => 0) =
      (1-(N:ℝ)⁻¹)*f b b := by
  let x := fun _ : Fin N => b
  let j := twoTypeRosterCountIndex x
  let θ : ParentId j ≃ Fin N := rosterEnumeration x (show twoTypeRosterCount x=j.val from rfl)
  let ν := linkedNeutralParent hN w hw j r (rosterShare hN x) b
  let U := uniformParent N hN
  let : IsProbabilityMeasure ν := linkedNeutralParent_probability _ _ _ _ _ _ _
  have hm : ν.map θ=U := by
    let i : Fin N := ⟨0,hN⟩
    exact (supported_linked_posterior_eq_count hN x x w hw r (.inr ⟨b,rfl,rfl⟩) i).symm.trans
      (physical_fixed_posterior_uniform hN b w hw r)
  have ht (a : ParentId j) : parentBackground a=b := (rosterEnumeration_type x (show twoTypeRosterCount x=j.val from rfl) a).symm
  let F (v : Fin N × Fin N) := if v.1=v.2 then (0:ℝ) else f b b
  have he : linkedPairExpectation hN w hw j r (rosterShare hN x) b b f (fun _ => 0) =
      ∫ v, F v ∂(U.prod U) := by
    rw [← hm,Measure.map_prod_map _ _ (measurable_of_countable θ) (measurable_of_countable θ),
      integral_map ((measurable_of_countable θ).prodMap (measurable_of_countable θ)).aemeasurable
        (measurable_of_countable F).aestronglyMeasurable]
    unfold linkedPairExpectation
    apply integral_congr_ae
    filter_upwards with v
    simp [F,ht]
  change linkedPairExpectation hN w hw j r (rosterShare hN x) b b f (fun _ => 0) = _
  rw [he,integral_prod _ Integrable.of_finite]
  have hrow (i : Fin N) : (∫ j, F (i,j) ∂U)=(1-(N:ℝ)⁻¹)*f b b := by
    have hf : (fun j => F (i,j))=({i}ᶜ : Set (Fin N)).indicator (fun _ => f b b) := by
      funext j
      by_cases h : i=j <;> simp [F,h,eq_comm]
    rw [hf,integral_indicator_const _ (measurableSet_singleton i).compl,smul_eq_mul,
      probReal_compl_eq_one_sub (measurableSet_singleton i)]
    simp [U,measureReal_def,uniformParent_singleton]
  simp only [hrow,integral_const,probReal_univ,one_smul]

noncomputable def classPairSurvival (x : ℕ → Fin N → Bool) (b : Bool) (m : ℕ) : ℝ :=
  ∏ k ∈ range m, (1-(parentClassSize (x k) b:ℝ)⁻¹)

theorem noSwitch_same_background_recursion (hN : 0<N) (x : ℕ → Fin N → Bool) (w : ℕ → ℝ)
    (hw : ∀ k,0<w k) (b : Bool) (m : ℕ) (hs : ∀ k<m, supportedRosterStep (x k) (x (k+1)))
    (hb : ∃ i, x m i=b) :
    rosterWordRead hN x w hw (fun _ => 0) linkedPairDistinct m (.inl (b,b))=classPairSurvival x b m := by
  induction m with
  | zero => simp [classPairSurvival,rosterWordRead,linkedPairDistinct]
  | succ m ih =>
    let F := rosterWordRead hN x w hw (fun _ => 0) linkedPairDistinct m
    have hp := lineage_background_present x b (m+1) hs hb m (Nat.le_succ m)
    have hprev : F (.inl (b,b)) = classPairSurvival x b m := ih (fun k hk => hs k (Nat.lt_succ_of_lt hk)) hp
    have hg (a : Bool) : F (.inr a)=0 := rosterWordRead_absorbed _ _ _ _ _ _ _ _
    change linkedPairExpectation _ _ _ _ _ _ b b (fun a c => F (.inl (a,c))) (fun a => F (.inr a)) = _
    simp only [hg,classPairSurvival,prod_range_succ]
    change _ = classPairSurvival x b m * _
    rw [← hprev]
    rcases hs m (Nat.lt_succ_self m) with ⟨h0,h1⟩ | ⟨c,hx,hy⟩
    · rw [linkedPairExpectation_eq _ _ _ _ _ _ _ _ h0 h1]
      cases b <;> simp [backgroundAverage,linkedHighChance,parentClassSize_false,parentClassSize_true,
        twoTypeRosterCountIndex] <;> ring
    · obtain ⟨i,hi⟩ := hb
      have he : c=b := by simpa [hy] using hi
      subst c
      rw [hx,fixed_distinct_action]
      simp [parentClassSize,mul_comm]

theorem noSwitch_same_background_survival (hN : 0<N) (x : ℕ → Fin N → Bool) (w : ℕ → ℝ)
    (hw : ∀ k,0<w k) (m : ℕ) (hs : ∀ k<m, supportedRosterStep (x k) (x (k+1)))
    (a c : Fin N) (hneq : a≠c) (b : Bool) (ha : x m a=b) (hc : x m c=b) :
    (∫ z, linkedPairDistinct (actualTrace (extendSelectedRoster (x 0) (wordRosters z)) m
      (fun t => (z t).1) a c) ∂(cond (selectedLinkedWord hN w hw (fun _ => 0) (x 0) m)
      (wordRosters ⁻¹' countAndTerminalRoster x a c))) = classPairSurvival x b m := by
  rw [actual_supported_count_genealogy hN x w hw _ _ m hs,typedPair,ite_eq_right hneq,ha,hc]
  exact noSwitch_same_background_recursion hN x w hw b m hs ⟨a,ha⟩

private theorem noSwitch_opposite_background_recursion (hN : 0<N) (x : ℕ → Fin N → Bool) (w : ℕ → ℝ)
    (hw : ∀ k,0<w k) (b c : Bool) (hbc : b≠c) (m : ℕ)
    (hinterior : ∀ k<m, 0<twoTypeRosterCount (x k) ∧ twoTypeRosterCount (x k)<N) :
    rosterWordRead hN x w hw (fun _ => 0) linkedPairDistinct m (.inl (b,c))=1 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have hh := hinterior m (Nat.lt_succ_self m)
    have he := ih (fun k hk => hinterior k (Nat.lt_succ_of_lt hk))
    simp only [rosterWordRead]
    rw [linkedPairExpectation_eq _ _ _ _ _ _ _ _ hh.1 hh.2]
    cases b <;> cases c <;> simp_all [backgroundAverage,linkedHighChance]

theorem noSwitch_opposite_background_survival (hN : 0<N) (x : ℕ → Fin N → Bool) (w : ℕ → ℝ)
    (hw : ∀ k,0<w k) (m : ℕ) (hs : ∀ k<m, supportedRosterStep (x k) (x (k+1)))
    (a c : Fin N) (hdiff : x m a≠x m c) :
    (∫ z, linkedPairDistinct (actualTrace (extendSelectedRoster (x 0) (wordRosters z)) m
      (fun t => (z t).1) a c) ∂(cond (selectedLinkedWord hN w hw (fun _ => 0) (x 0) m)
      (wordRosters ⁻¹' countAndTerminalRoster x a c))) = 1 := by
  have both (b : Bool) : ∃ i, x m i=b := by
    by_cases h : x m a=b
    · exact ⟨a,h⟩
    · exact ⟨c,by cases b <;> cases ha : x m a <;> cases hc : x m c <;> simp_all⟩
  have hmid (k : ℕ) (hk : k<m) : 0<twoTypeRosterCount (x k) ∧ twoTypeRosterCount (x k)<N := by
    obtain ⟨i,hi⟩ := lineage_background_present x true m hs (both true) k hk.le
    obtain ⟨j,hj⟩ := lineage_background_present x false m hs (both false) k hk.le
    have hl : 0<Fintype.card {j // x k j=false} := Fintype.card_pos_iff.mpr ⟨⟨j,hj⟩⟩
    rw [lowRosterCount] at hl
    exact ⟨Fintype.card_pos_iff.mpr ⟨⟨i,hi⟩⟩,by omega⟩
  have hneq : a≠c := fun h => hdiff (congrArg (x m) h)
  rw [actual_supported_count_genealogy hN x w hw _ _ m hs,typedPair,ite_eq_right hneq]
  exact noSwitch_opposite_background_recursion hN x w hw _ _ hdiff m hmid

end Rhone.MarkovChain.TwoTypeAugmented
