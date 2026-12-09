/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.TwoTypeAncestry.ParentPattern
public import Rhone.Coalescent.TwoTypeAncestry.StationaryPhysicalWord
public import Rhone.MarkovChain.PerronFrobenius.IndependentFiniteRow

/-! # Pair merger probabilities conditional on consecutive allele counts and sampled types -/

@[expose] public section

namespace Rhone.MarkovChain.TwoTypeAugmented

open Finset Function MeasureTheory ProbabilityTheory TwoTypeCapture
open scoped ENNReal

variable {N : ℕ}
  (hN : 0 < N) (w ρ ε : ℝ) (hw : 0 ≤ w)
  (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) (hε : ε ∈ Set.Icc (0 : ℝ) 1)

theorem blockParentMeasure_low_singleton (j : Fin (N + 1)) (hj₀ : 0 < j.val)
    (hjN : j.val < N) (b : Bool) (a : Fin (N - j.val)) :
    (blockParentMeasure hN j w ρ ε hw hρ hε b).real {Sum.inl a} =
      (1 - (posteriorHigh j hw hρ hε b : ℝ)) / ((N - j.val : ℕ) : ℝ) := by
  let p := posteriorHigh j hw hρ hε b
  have hh : (Sum.inr : Fin j.val → ParentId j) ⁻¹' {Sum.inl a} = ∅ := by ext; simp
  have hl : (Sum.inl : Fin (N - j.val) → ParentId j) ⁻¹' {Sum.inl a} = {a} := by ext; simp
  rw [blockParentMeasure, dite_eq_right hj₀.ne', dite_eq_right hjN.ne, measureReal_def,
    Measure.add_apply, Measure.smul_apply, Measure.smul_apply, smul_eq_mul, smul_eq_mul,
    highParentIdentity, lowParentIdentity,
    Measure.map_apply measurable_inr (measurableSet_singleton _),
    Measure.map_apply measurable_inl (measurableSet_singleton _), hh, hl, measure_empty,
    mul_zero, zero_add]
  change (ENNReal.ofReal (1 - (p : ℝ)) * uniformParent (N-j.val) (Nat.sub_pos_of_lt hjN) {a}).toReal = _
  rw [uniformParent_singleton, ENNReal.toReal_mul, ENNReal.toReal_ofReal (sub_nonneg.mpr p.property.2),
    ENNReal.toReal_inv, ENNReal.toReal_natCast, div_eq_mul_inv]

theorem blockParentMeasure_pair_merger (j : Fin (N + 1)) (hj₀ : 0 < j.val)
    (hjN : j.val < N) (b c : Bool) :
    ((blockParentMeasure hN j w ρ ε hw hρ hε b).prod
      (blockParentMeasure hN j w ρ ε hw hρ hε c)).real {z | z.1 = z.2} =
      (posteriorHigh j hw hρ hε b : ℝ) * (posteriorHigh j hw hρ hε c : ℝ) / (j.val : ℝ) +
      (1 - (posteriorHigh j hw hρ hε b : ℝ)) * (1 - (posteriorHigh j hw hρ hε c : ℝ)) /
        ((N - j.val : ℕ) : ℝ) := by
  classical
  let μ := blockParentMeasure hN j w ρ ε hw hρ hε b
  let ν := blockParentMeasure hN j w ρ ε hw hρ hε c
  let _ : IsProbabilityMeasure μ := blockParentMeasure_probability hN j w ρ ε hw hρ hε b
  let _ : IsProbabilityMeasure ν := blockParentMeasure_probability hN j w ρ ε hw hρ hε c
  have hd :
      (μ.prod ν).real {z | z.1 = z.2} =
        ∑ a : ParentId j, μ.real {a} * ν.real {a} := by
    simpa only [id_eq, decide_eq_true_eq, Set.ofPred_eq_eq_singleton, Set.ofPred_eq_eq_singleton'] using
      (measureReal_prod_state_step μ ν id (fun a d => decide (a = d)) true)
  rw [hd, Fintype.sum_sum_type]
  simp only [μ, ν, blockParentMeasure_low_singleton hN w ρ ε hw hρ hε j hj₀ hjN,
    blockParentMeasure_high_singleton hN w ρ ε hw hρ hε j hj₀ hjN,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hj : (j.val : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hj₀.ne'
  have hk : ((N - j.val : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.sub_pos_of_lt hjN).ne'
  field_simp
  ring

theorem physicalBackwardSampleRow_pair_merger
    (ρ ε : unitInterval) (r c : Fin N → Bool) (e : Fin 2 ↪ Fin N)
    (hj₀ : 0 < twoTypeRosterCount r) (hjN : twoTypeRosterCount r < N)
    (hobs : twoTypeRosterRow N w hw ρ ε r {c} ≠ 0) :
    let j := twoTypeRosterCountIndex r
    let p (b : Bool) := (posteriorHigh j hw ρ.property ε.property b : ℝ)
    (physicalBackwardSampleRow hN w hw ρ ε r c e).real {a | a 0 = a 1} =
      p (c (e 0)) * p (c (e 1)) / (j.val : ℝ) +
        (1 - p (c (e 0))) * (1 - p (c (e 1))) / ((N - j.val : ℕ) : ℝ) := by
  classical
  dsimp only
  let j := twoTypeRosterCountIndex r
  let θ := (rosterEnumeration r (show twoTypeRosterCount r = j.val from rfl)).symm
  let a : unitInterval := ⟨highParentFraction N w j, highParentFraction_mem_Icc hjN.le hw⟩
  let μ i := blockParentMeasure hN j w ρ ε hw ρ.property ε.property (c (e i))
  have hcols (i : Fin N) : 0 < twoTypeChildLikelihood a ρ ε (c i) := by
    change 0 < twoTypeChildLikelihood
      ⟨highParentFraction N w (twoTypeRosterCount r), highParentFraction_mem_Icc hjN.le hw⟩ ρ ε (c i)
    rw [twoTypeChildLikelihood_eq_model hjN.le hw ρ ε (c i)]
    exact observed_likelihood_pos_of_rosterRow_ne_zero w hw ρ ε r c hobs i
  have hpair : rosterPairArray hN w hw ρ ε r (Prod.snd ⁻¹' {c}) ≠ 0 := by
    rwa [rosterPairArray_child_event]
  have hmap : (physicalBackwardSampleRow hN w hw ρ ε r c e).map
      (fun z (i : Fin 2) => θ (z i)) = Measure.pi μ := by
    unfold physicalBackwardSampleRow conditionalPhysicalParentArrays
    rw [ite_eq_right hpair, Measure.map_map (measurable_of_countable _) (measurable_of_countable _)]
    have hret := conditional_twoTypeRosterRetainedAssignment hj₀ hjN r rfl c a ρ ε hcols e
    unfold rosterPairArray physicalRosterPair
    have hi : 0 < twoTypeRosterCount r ∧ twoTypeRosterCount r < N := ⟨hj₀, hjN⟩
    rw [dite_eq_left hi]
    refine hret.trans ?_
    congr 1
    funext i
    unfold μ blockParentMeasure
    rw [dite_eq_right (show j.val ≠ 0 from hj₀.ne'), dite_eq_right (show j.val ≠ N from hjN.ne)]
    have hp : twoTypeHighParentPosterior a ρ ε (c (e i)) =
        if c (e i) then highParentGivenHigh N w ρ ε j else highParentGivenLow N w ρ ε j :=
      twoTypeHighParentPosterior_eq_model hjN.le hw ρ ε (c (e i))
    rw [twoTypeParentPosterior, hp]
    cases c (e i) <;> simp [posteriorHigh] <;> rfl
  have hphysical : (physicalBackwardSampleRow hN w hw ρ ε r c e).real {z | z 0 = z 1} =
      (Measure.pi μ).real {z | z 0 = z 1} := by
    rw [← hmap, map_measureReal_apply (measurable_of_countable _) MeasurableSet.of_discrete]
    congr 1
    ext z
    exact θ.injective.eq_iff.symm
  let _ (i : Fin 2) : IsProbabilityMeasure (μ i) :=
    blockParentMeasure_probability hN j w ρ ε hw ρ.property ε.property (c (e i))
  have hprod : (Measure.pi μ).real {z | z 0 = z 1} =
      ((μ 0).prod (μ 1)).real {z | z.1 = z.2} := by
    rw [← (measurePreserving_piFinTwo μ).map_eq,
      map_measureReal_apply (MeasurableEquiv.piFinTwo _).measurable MeasurableSet.of_discrete]
    rfl
  rw [hphysical, hprod]
  exact blockParentMeasure_pair_merger hN w ρ ε hw ρ.property ε.property j hj₀ hjN
    (c (e 0)) (c (e 1))

def pairCountObservation (e : Fin 2 ↪ Fin N) (k : ℕ) (b c : Bool) :
    Set ((Fin N → Fin N) × (Fin N → Bool)) :=
  {z | twoTypeRosterCount z.2 = k ∧ z.2 (e 0) = b ∧ z.2 (e 1) = c}

theorem rosterPairArray_pair_merger_given_count
    (ρ ε : unitInterval) (r : Fin N → Bool) (e : Fin 2 ↪ Fin N) (k : ℕ) (b c : Bool)
    (hj₀ : 0 < twoTypeRosterCount r) (hjN : twoTypeRosterCount r < N)
    (hobs : rosterPairArray hN w hw ρ ε r (pairCountObservation e k b c) ≠ 0) :
    let j := twoTypeRosterCountIndex r
    let p (b : Bool) := (posteriorHigh j hw ρ.property ε.property b : ℝ)
    (cond (rosterPairArray hN w hw ρ ε r) (pairCountObservation e k b c)).real
        {z | z.1 (e 0) = z.1 (e 1)} =
      p b * p c / (j.val : ℝ) + (1 - p b) * (1 - p c) / ((N - j.val : ℕ) : ℝ) := by
  classical
  dsimp only
  let M := rosterPairArray hN w hw ρ ε r
  let O := pairCountObservation e k b c
  let E : Set ((Fin N → Fin N) × (Fin N → Bool)) := {z | z.1 (e 0) = z.1 (e 1)}
  let j := twoTypeRosterCountIndex r
  let p (b : Bool) := (posteriorHigh j hw ρ.property ε.property b : ℝ)
  let q := p b * p c / (j.val : ℝ) + (1 - p b) * (1 - p c) / ((N - j.val : ℕ) : ℝ)
  let C := {v : Fin N → Bool // twoTypeRosterCount v = k ∧ v (e 0) = b ∧ v (e 1) = c}
  let B (v : C) : Set ((Fin N → Fin N) × (Fin N → Bool)) := Prod.snd ⁻¹' {v.val}
  have hO : O = ⋃ v, B v := by
    ext z
    constructor
    · exact fun hz => Set.mem_iUnion.mpr ⟨⟨z.2, hz⟩, rfl⟩
    · intro hz
      obtain ⟨v, hv⟩ := Set.mem_iUnion.mp hz
      have he : z.2 = v.val := hv
      change twoTypeRosterCount z.2 = k ∧ z.2 (e 0) = b ∧ z.2 (e 1) = c
      rw [he]
      exact v.property
  have hd : Pairwise (Disjoint on B) := by
    intro a d had
    exact Set.disjoint_left.mpr fun z ha hd => had (Subtype.ext (ha.symm.trans hd))
  have hjoin : O ∩ E = ⋃ v, B v ∩ E := by rw [hO, Set.iUnion_inter]
  have hdJ : Pairwise (Disjoint on fun v => B v ∩ E) :=
    fun a d had => (hd had).mono Set.inter_subset_left Set.inter_subset_left
  have hpiece (v : C) : M.real (B v ∩ E) = M.real (B v) * q := by
    let V := conditionalPhysicalParentArrays hN w hw ρ ε r v.val
    have hchild : M (B v) = twoTypeRosterRow N w hw ρ ε r {v.val} :=
      rosterPairArray_child_event hN w hw ρ ε r v.val
    by_cases hm : M (B v) = 0
    · have hz : M (B v ∩ E) = 0 := le_antisymm
        ((measure_mono Set.inter_subset_left).trans_eq hm) bot_le
      simp [measureReal_def, hm, hz]
    have hE : V.real E = q := by
      have hrow := physicalBackwardSampleRow_pair_merger hN w hw ρ ε r v.val e hj₀ hjN
        (hchild ▸ hm)
      unfold physicalBackwardSampleRow at hrow
      rw [map_measureReal_apply (measurable_of_countable _) MeasurableSet.of_discrete] at hrow
      change V.real E = _ at hrow
      simpa only [q, p, j, v.property.2.1, v.property.2.2] using hrow
    have hsupp : V.real (B v ∩ E) = V.real E := by
      unfold V conditionalPhysicalParentArrays
      rw [ite_eq_right hm]
      simp only [measureReal_def, ProbabilityTheory.cond_apply MeasurableSet.of_discrete,
        B, ← Set.inter_assoc, Set.inter_self]
    have hweight : M.real (B v) = (twoTypeRosterChain N w hw ρ ε).P r v.val := by
      rw [measureReal_def, hchild]
      rfl
    rw [rosterPairArray_real_eq_childProb_mul_cond hN w hw ρ ε r v.val _ Set.inter_subset_left,
      ← hweight, hsupp, hE]
  have hmass : M.real (O ∩ E) = M.real O * q := by
    rw [hjoin, hO, measureReal_iUnion_fintype hdJ (fun _ => MeasurableSet.of_discrete),
      measureReal_iUnion_fintype hd (fun _ => MeasurableSet.of_discrete),
      Finset.sum_mul]
    exact Finset.sum_congr rfl fun v _ => hpiece v
  have hn : M.real O ≠ 0 := ENNReal.toReal_ne_zero.mpr ⟨hobs, measure_ne_top _ _⟩
  change (cond M O).real E = q
  rw [measureReal_def, ProbabilityTheory.cond_apply MeasurableSet.of_discrete,
    ENNReal.toReal_mul, ENNReal.toReal_inv]
  change (M.real O)⁻¹ * M.real (O ∩ E) = q
  rw [hmass, ← mul_assoc, inv_mul_cancel₀ hn, one_mul]

theorem posteriorHigh_inherited (j : Fin (N + 1)) (hw' : 0 < w)
    (hj₀ : 0 < j.val) (hjN : j.val < N) (b : Bool) :
    (posteriorHigh j hw (ρ := 1) (ε := 0) (by simp) (by simp) b : ℝ) =
      if b then 1 else 0 := by
  have ha : 0 < highParentFraction N w j := by
    unfold highParentFraction
    have hnum : 0 < (j.val : ℝ) * w := mul_pos (by exact_mod_cast hj₀) hw'
    have hgap : 0 < (N : ℝ) - j.val := sub_pos.mpr (by exact_mod_cast hjN)
    exact div_pos hnum (add_pos hnum hgap)
  cases b <;> simp [posteriorHigh, highParentGivenHigh, highParentGivenLow, highChildProb, ha.ne']

theorem blockParentMeasure_inherited_pair_merger (j : Fin (N + 1))
    (hw' : 0 < w) (hj₀ : 0 < j.val) (hjN : j.val < N) (b c : Bool) :
    ((blockParentMeasure hN j w 1 0 hw (by simp) (by simp) b).prod
      (blockParentMeasure hN j w 1 0 hw (by simp) (by simp) c)).real {z | z.1 = z.2} =
      if b = c then if b then 1 / (j.val : ℝ) else 1 / ((N - j.val : ℕ) : ℝ) else 0 := by
  rw [blockParentMeasure_pair_merger hN w 1 0 hw (by simp) (by simp) j hj₀ hjN,
    posteriorHigh_inherited w hw j hw' hj₀ hjN, posteriorHigh_inherited w hw j hw' hj₀ hjN]
  cases b <;> cases c <;> simp

theorem rosterPairArray_inherited_pair_merger_given_count (r : Fin N → Bool)
    (e : Fin 2 ↪ Fin N) (k : ℕ) (b c : Bool)
    (hw' : 0 < w) (hj₀ : 0 < twoTypeRosterCount r) (hjN : twoTypeRosterCount r < N)
    (hobs : rosterPairArray hN w hw 1 0 r (pairCountObservation e k b c) ≠ 0) :
    (cond (rosterPairArray hN w hw 1 0 r) (pairCountObservation e k b c)).real
      {z | z.1 (e 0) = z.1 (e 1)} =
        if b = c then
          if b then 1 / (twoTypeRosterCount r : ℝ) else 1 / ((N - twoTypeRosterCount r : ℕ) : ℝ)
        else 0 := by
  let j := twoTypeRosterCountIndex r
  have h := rosterPairArray_pair_merger_given_count hN w hw 1 0 r e k b c hj₀ hjN hobs
  change _ = (posteriorHigh j hw (ρ := 1) (ε := 0) (by simp) (by simp) b : ℝ) *
      (posteriorHigh j hw (ρ := 1) (ε := 0) (by simp) (by simp) c : ℝ) / (j.val : ℝ) +
      (1 - (posteriorHigh j hw (ρ := 1) (ε := 0) (by simp) (by simp) b : ℝ)) *
      (1 - (posteriorHigh j hw (ρ := 1) (ε := 0) (by simp) (by simp) c : ℝ)) /
        ((N - j.val : ℕ) : ℝ) at h
  rw [posteriorHigh_inherited w hw j hw' hj₀ hjN, posteriorHigh_inherited w hw j hw' hj₀ hjN] at h
  rw [h]
  cases b <;> cases c <;> simp [j, twoTypeRosterCountIndex]

#print axioms blockParentMeasure_pair_merger
#print axioms physicalBackwardSampleRow_pair_merger
#print axioms rosterPairArray_pair_merger_given_count
#print axioms blockParentMeasure_inherited_pair_merger
#print axioms rosterPairArray_inherited_pair_merger_given_count

end Rhone.MarkovChain.TwoTypeAugmented
