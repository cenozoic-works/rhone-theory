/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.MarkovChain.TwoTypeAncestry.ParentCapture
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Distributions.Uniform

/-! # Conditional parent assignments for independently sampled parent and child types -/

@[expose] public section

noncomputable section

namespace Rhone.MarkovChain

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

theorem conditional_pi_rectangle {I : Type*} [Fintype I] {X : I → Type*}
    [∀ i, MeasurableSpace (X i)] (μ : ∀ i, Measure (X i)) [∀ i, IsFiniteMeasure (μ i)]
    (A : ∀ i, Set (X i)) (hA : ∀ i, MeasurableSet (A i)) (hpos : ∀ i, μ i (A i) ≠ 0) :
    cond (Measure.pi μ) (Set.univ.pi A) = Measure.pi (fun i => cond (μ i) (A i)) := by
  let _ (i : I) : IsProbabilityMeasure (cond (μ i) (A i)) := cond_isProbabilityMeasure (hpos i)
  symm
  apply Measure.pi_eq
  intro B _
  change (cond (Measure.pi μ) (Set.univ.pi A)) (Set.univ.pi B) =
    ∏ i, (cond (μ i) (A i)) (B i)
  rw [cond_apply (MeasurableSet.univ_pi hA), ← Set.pi_inter_distrib, Measure.pi_pi, Measure.pi_pi]
  simp_rw [cond_apply (hA _)]
  rw [ENNReal.prod_inv_distrib (by
    intro i _ j _ _
    exact Or.inl (hpos i)), ← prod_mul_distrib]

theorem conditional_parentAssignment_pi {I : Type*} [Fintype I] {P C : I → Type*}
    [∀ i, MeasurableSpace (P i)] [∀ i, MeasurableSpace (C i)] [∀ i, MeasurableSingletonClass (C i)]
    (μ : ∀ i, Measure (P i × C i)) [∀ i, IsFiniteMeasure (μ i)] (c : ∀ i, C i)
    (hpos : ∀ i, μ i (Prod.snd ⁻¹' {c i}) ≠ 0) :
    (cond (Measure.pi μ) {z | ∀ i, (z i).2 = c i}).map (fun z i => (z i).1) =
      Measure.pi (fun i => (cond (μ i) (Prod.snd ⁻¹' {c i})).map Prod.fst) := by
  let A (i : I) : Set (P i × C i) := Prod.snd ⁻¹' {c i}
  have hA (i : I) : MeasurableSet (A i) := measurable_snd (measurableSet_singleton (c i))
  have he : {z : ∀ i, P i × C i | ∀ i, (z i).2 = c i} = Set.univ.pi A := by
    ext z
    simp [A]
  rw [he, conditional_pi_rectangle μ A hA hpos]
  let _ (i : I) : IsProbabilityMeasure (cond (μ i) (A i)) := cond_isProbabilityMeasure (hpos i)
  exact Measure.pi_map_pi (fun _ => measurable_fst.aemeasurable)

def parentClassUniform (n : ℕ) (hn : 0 < n) : Measure (Fin n) :=
  letI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  (PMF.uniformOfFintype (Fin n)).toMeasure

instance (n : ℕ) (hn : 0 < n) : IsProbabilityMeasure (parentClassUniform n hn) := by
  unfold parentClassUniform
  infer_instance

def lowParentIdentity {l h : ℕ} (hl : 0 < l) : Measure (Fin l ⊕ Fin h) :=
  (parentClassUniform l hl).map Sum.inl

def highParentIdentity {l h : ℕ} (hh : 0 < h) : Measure (Fin l ⊕ Fin h) :=
  (parentClassUniform h hh).map Sum.inr

private instance {l h : ℕ} (hl : 0 < l) :
    IsProbabilityMeasure (lowParentIdentity (h := h) hl) := by
  unfold lowParentIdentity
  infer_instance

private instance {l h : ℕ} (hh : 0 < h) :
    IsProbabilityMeasure (highParentIdentity (l := l) hh) := by
  unfold highParentIdentity
  infer_instance

def twoTypeParentChildPair {l h : ℕ} (hl : 0 < l) (hh : 0 < h)
    (a ρ ε : unitInterval) : Measure ((Fin l ⊕ Fin h) × Bool) :=
  ENNReal.ofReal (a : ℝ) • (highParentIdentity (l := l) hh).prod (bernoulliMeasure true false ρ) +
    ENNReal.ofReal (1 - (a : ℝ)) •
      (lowParentIdentity (h := h) hl).prod (bernoulliMeasure true false ε)

instance {l h : ℕ} (hl : 0 < l) (hh : 0 < h) (a ρ ε : unitInterval) :
    IsProbabilityMeasure (twoTypeParentChildPair hl hh a ρ ε) := by
  constructor
  simp only [twoTypeParentChildPair, Measure.add_apply, Measure.smul_apply, measure_univ,
    smul_eq_mul, mul_one, ← ENNReal.ofReal_add a.property.1 (sub_nonneg.mpr a.property.2)]
  have ha : (a : ℝ) + (1 - (a : ℝ)) = 1 := by ring
  rw [ha, ENNReal.ofReal_one]

def childTypeLikelihood (p : unitInterval) (b : Bool) : ℝ :=
  if b then (p : ℝ) else 1 - (p : ℝ)

private theorem childTypeLikelihood_nonneg (p : unitInterval) (b : Bool) :
    0 ≤ childTypeLikelihood p b := by
  cases b with
  | false => exact sub_nonneg.mpr p.property.2
  | true => exact p.property.1

private theorem bernoulliMeasure_childType (p : unitInterval) (b : Bool) :
    bernoulliMeasure true false p {b} = ENNReal.ofReal (childTypeLikelihood p b) := by
  have he (q : unitInterval) : (unitInterval.toNNReal q : ℝ≥0∞) = ENNReal.ofReal (q : ℝ) := by
    exact (ENNReal.ofReal_coe_nnreal (p := unitInterval.toNNReal q)).symm
  cases b <;> simp [childTypeLikelihood, he, unitInterval.coe_symm_eq]

def twoTypeChildLikelihood (a ρ ε : unitInterval) (b : Bool) : ℝ :=
  (a : ℝ) * childTypeLikelihood ρ b + (1 - (a : ℝ)) * childTypeLikelihood ε b

def twoTypeHighParentPosterior (a ρ ε : unitInterval) (b : Bool) : ℝ :=
  (a : ℝ) * childTypeLikelihood ρ b / twoTypeChildLikelihood a ρ ε b

def twoTypeParentPosterior {l h : ℕ} (hl : 0 < l) (hh : 0 < h)
    (a ρ ε : unitInterval) (b : Bool) : Measure (Fin l ⊕ Fin h) :=
  ENNReal.ofReal (twoTypeHighParentPosterior a ρ ε b) • highParentIdentity hh +
    ENNReal.ofReal (1 - twoTypeHighParentPosterior a ρ ε b) • lowParentIdentity hl

private theorem twoTypeParentChildPair_apply_prod {l h : ℕ} (hl : 0 < l) (hh : 0 < h)
    (a ρ ε : unitInterval) (b : Bool) (A : Set (Fin l ⊕ Fin h)) :
    twoTypeParentChildPair hl hh a ρ ε (A ×ˢ {b}) =
      ENNReal.ofReal ((a : ℝ) * childTypeLikelihood ρ b) * highParentIdentity hh A +
      ENNReal.ofReal ((1 - (a : ℝ)) * childTypeLikelihood ε b) * lowParentIdentity hl A := by
  simp only [twoTypeParentChildPair, Measure.add_apply, Measure.smul_apply, smul_eq_mul,
    Measure.prod_prod, bernoulliMeasure_childType,
    ENNReal.ofReal_mul' (childTypeLikelihood_nonneg _ _)]
  ac_rfl

theorem twoTypeParentChildPair_type_prob {l h : ℕ} (hl : 0 < l) (hh : 0 < h)
    (a ρ ε : unitInterval) (b : Bool) :
    twoTypeParentChildPair hl hh a ρ ε (Prod.snd ⁻¹' {b}) =
      ENNReal.ofReal (twoTypeChildLikelihood a ρ ε b) := by
  have he : (Prod.snd : (Fin l ⊕ Fin h) × Bool → Bool) ⁻¹' {b} =
      Set.univ ×ˢ ({b} : Set Bool) := by ext x; simp
  rw [he, twoTypeParentChildPair_apply_prod]
  simp only [measure_univ, mul_one, twoTypeChildLikelihood]
  exact (ENNReal.ofReal_add (mul_nonneg a.property.1 (childTypeLikelihood_nonneg _ _))
    (mul_nonneg (sub_nonneg.mpr a.property.2) (childTypeLikelihood_nonneg _ _))).symm

theorem conditional_twoTypeParentChildPair_map_fst {l h : ℕ} (hl : 0 < l) (hh : 0 < h)
    (a ρ ε : unitInterval) (b : Bool) (hb : 0 < twoTypeChildLikelihood a ρ ε b) :
    (cond (twoTypeParentChildPair hl hh a ρ ε) (Prod.snd ⁻¹' {b})).map Prod.fst =
      twoTypeParentPosterior hl hh a ρ ε b := by
  ext A hA
  have he : (Prod.snd ⁻¹' {b}) ∩ (Prod.fst ⁻¹' A) = A ×ˢ ({b} : Set Bool) := by
    ext x; simp [and_comm]
  have hlow : 1 - twoTypeHighParentPosterior a ρ ε b =
      (1 - (a : ℝ)) * childTypeLikelihood ε b / twoTypeChildLikelihood a ρ ε b := by
    unfold twoTypeHighParentPosterior
    rw [sub_div' hb.ne', one_mul, twoTypeChildLikelihood, add_sub_cancel_left]
  rw [Measure.map_apply measurable_fst hA, cond_apply (measurable_snd (measurableSet_singleton b)),
    he, twoTypeParentChildPair_type_prob, twoTypeParentChildPair_apply_prod]
  simp only [twoTypeParentPosterior, Measure.add_apply, Measure.smul_apply, smul_eq_mul]
  rw [hlow, twoTypeHighParentPosterior, ENNReal.ofReal_div_of_pos hb, ENNReal.ofReal_div_of_pos hb,
    div_eq_mul_inv, div_eq_mul_inv, mul_add]
  ac_rfl

theorem conditional_twoType_parentAssignment {I : Type*} [Fintype I] {l h : ℕ}
    (hl : 0 < l) (hh : 0 < h) (a ρ ε : unitInterval) (c : I → Bool)
    (hpos : ∀ i, 0 < twoTypeChildLikelihood a ρ ε (c i)) :
    (cond (Measure.pi (fun _ : I => twoTypeParentChildPair hl hh a ρ ε))
      {z | ∀ i, (z i).2 = c i}).map (fun z i => (z i).1) =
        Measure.pi (fun i => twoTypeParentPosterior hl hh a ρ ε (c i)) := by
  rw [conditional_parentAssignment_pi (fun _ : I => twoTypeParentChildPair hl hh a ρ ε) c]
  · congr 1
    funext i
    exact conditional_twoTypeParentChildPair_map_fst hl hh a ρ ε (c i) (hpos i)
  · intro i
    rw [twoTypeParentChildPair_type_prob]
    exact (ENNReal.ofReal_pos.mpr (hpos i)).ne'

theorem twoTypeHighParentPosterior_eq_model {N j : ℕ} {w : ℝ}
    (hj : j ≤ N) (hw : 0 ≤ w) (ρ ε : unitInterval) (b : Bool) :
    twoTypeHighParentPosterior ⟨highParentFraction N w j, highParentFraction_mem_Icc hj hw⟩ ρ ε b =
      if b then highParentGivenHigh N w ρ ε j else highParentGivenLow N w ρ ε j := by
  cases b <;> simp [twoTypeHighParentPosterior, twoTypeChildLikelihood, childTypeLikelihood,
    highParentGivenHigh, highParentGivenLow, highChildProb]

theorem twoTypeChildLikelihood_eq_model {N j : ℕ} {w : ℝ}
    (hj : j ≤ N) (hw : 0 ≤ w) (ρ ε : unitInterval) (b : Bool) :
    twoTypeChildLikelihood ⟨highParentFraction N w j, highParentFraction_mem_Icc hj hw⟩ ρ ε b =
      if b then highChildProb N w ρ ε j else 1 - highChildProb N w ρ ε j := by
  cases b with
  | false =>
    simp [twoTypeChildLikelihood, childTypeLikelihood, highChildProb]
    ring
  | true => simp [twoTypeChildLikelihood, childTypeLikelihood, highChildProb]

theorem parentClassUniform_singleton (n : ℕ) (hn : 0 < n) (p : Fin n) :
    parentClassUniform n hn {p} = (n : ℝ≥0∞)⁻¹ := by
  unfold parentClassUniform
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  simp [PMF.uniformOfFintype_apply]

theorem twoTypeParentPosterior_singleton_high {l h : ℕ} (hl : 0 < l) (hh : 0 < h)
    (a ρ ε : unitInterval) (b : Bool) (p : Fin h) :
    twoTypeParentPosterior hl hh a ρ ε b {Sum.inr p} =
      ENNReal.ofReal (twoTypeHighParentPosterior a ρ ε b) / (h : ℝ≥0∞) := by
  have hi : (Sum.inr : Fin h → Fin l ⊕ Fin h) ⁻¹' {Sum.inr p} = {p} := by ext q; simp
  have hlo : (Sum.inl : Fin l → Fin l ⊕ Fin h) ⁻¹' {Sum.inr p} = ∅ := by ext q; simp
  have hs : MeasurableSet ({Sum.inr p} : Set (Fin l ⊕ Fin h)) := by
    simp [measurableSet_sum_iff, hi, hlo]
  simp only [twoTypeParentPosterior, highParentIdentity, lowParentIdentity, Measure.add_apply,
    Measure.smul_apply, smul_eq_mul]
  rw [Measure.map_apply measurable_inr hs, Measure.map_apply measurable_inl hs, hi, hlo,
    parentClassUniform_singleton, measure_empty, mul_zero, add_zero, div_eq_mul_inv]

theorem twoTypeParentPosterior_singleton_low {l h : ℕ} (hl : 0 < l) (hh : 0 < h)
    (a ρ ε : unitInterval) (b : Bool) (p : Fin l) :
    twoTypeParentPosterior hl hh a ρ ε b {Sum.inl p} =
      ENNReal.ofReal (1 - twoTypeHighParentPosterior a ρ ε b) / (l : ℝ≥0∞) := by
  have hi : (Sum.inr : Fin h → Fin l ⊕ Fin h) ⁻¹' {Sum.inl p} = ∅ := by ext q; simp
  have hlo : (Sum.inl : Fin l → Fin l ⊕ Fin h) ⁻¹' {Sum.inl p} = {p} := by ext q; simp
  have hs : MeasurableSet ({Sum.inl p} : Set (Fin l ⊕ Fin h)) := by
    simp [measurableSet_sum_iff, hi, hlo]
  simp only [twoTypeParentPosterior, highParentIdentity, lowParentIdentity, Measure.add_apply,
    Measure.smul_apply, smul_eq_mul]
  rw [Measure.map_apply measurable_inr hs, Measure.map_apply measurable_inl hs, hi, hlo,
    parentClassUniform_singleton, measure_empty, mul_zero, zero_add, div_eq_mul_inv]

theorem conditional_twoType_modelParentAssignment {I : Type*} [Fintype I] {N j : ℕ}
    (hj : 0 < j) (hjN : j < N) {w : ℝ} (hw : 0 ≤ w) (ρ ε : unitInterval) (c : I → Bool)
    (hpos : ∀ i, 0 < if c i then highChildProb N w ρ ε j else 1 - highChildProb N w ρ ε j) :
    let a : unitInterval := ⟨highParentFraction N w j, highParentFraction_mem_Icc hjN.le hw⟩
    let μ := twoTypeParentChildPair (Nat.sub_pos_of_lt hjN) hj a ρ ε
    (cond (Measure.pi (fun _ : I => μ)) {z | ∀ i, (z i).2 = c i}).map
      (fun z i => (z i).1) =
      Measure.pi (fun i =>
        let p := if c i then highParentGivenHigh N w ρ ε j else highParentGivenLow N w ρ ε j
        ENNReal.ofReal p • highParentIdentity (l := N - j) hj +
          ENNReal.ofReal (1 - p) • lowParentIdentity (h := j) (Nat.sub_pos_of_lt hjN)) := by
  let a : unitInterval := ⟨highParentFraction N w j, highParentFraction_mem_Icc hjN.le hw⟩
  have hObs (i : I) : 0 < twoTypeChildLikelihood a ρ ε (c i) := by
    have he : twoTypeChildLikelihood a ρ ε (c i) = _ :=
      twoTypeChildLikelihood_eq_model hjN.le hw ρ ε (c i)
    rw [he]
    exact hpos i
  have h := conditional_twoType_parentAssignment (Nat.sub_pos_of_lt hjN) hj a ρ ε c hObs
  change (cond (Measure.pi (fun _ : I => twoTypeParentChildPair
      (Nat.sub_pos_of_lt hjN) hj a ρ ε)) {z | ∀ i, (z i).2 = c i}).map
    (fun z i => (z i).1) = _
  rw [h]
  congr 1
  funext i
  have he : twoTypeHighParentPosterior a ρ ε (c i) = _ :=
    twoTypeHighParentPosterior_eq_model hjN.le hw ρ ε (c i)
  rw [twoTypeParentPosterior, he]

end Rhone.MarkovChain
