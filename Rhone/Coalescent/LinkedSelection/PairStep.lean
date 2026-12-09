/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.TwoTypeAncestry.ConditionalPairMerger

/-!
# Linked neutral parent draws conditional on an inherited selected background

Source: barton_etheridge_sturm2004, Section 3. -/

@[expose] public section

namespace Rhone.MarkovChain.TwoTypeAugmented

open Finset Function MeasureTheory ProbabilityTheory TwoTypeCapture Filter Topology
open scoped ENNReal

noncomputable def donorMix {A : Type*} [MeasurableSpace A] (r : unitInterval) (μ ν : Measure A) :
    Measure A := ENNReal.ofReal (1-(r : ℝ)) • μ + ENNReal.ofReal (r : ℝ) • ν

theorem donorMix_probability {A : Type*} [MeasurableSpace A] (r : unitInterval)
    (μ ν : Measure A) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (donorMix r μ ν) := by
  constructor
  simp only [donorMix, Measure.add_apply, Measure.smul_apply, smul_eq_mul, measure_univ, mul_one]
  rw [← ENNReal.ofReal_add (sub_nonneg.mpr r.property.2) r.property.1]
  simp

theorem donorMix_real {A : Type*} [MeasurableSpace A] (r : unitInterval)
    (μ ν : Measure A) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (s : Set A) :
    (donorMix r μ ν).real s = (1-(r : ℝ))*μ.real s + (r : ℝ)*ν.real s := by
  rw [donorMix, measureReal_add_apply (by simp [Measure.smul_apply, ENNReal.mul_ne_top])
      (by simp [Measure.smul_apply, ENNReal.mul_ne_top]), measureReal_ennreal_smul_apply, measureReal_ennreal_smul_apply,
    ENNReal.toReal_ofReal (sub_nonneg.mpr r.property.2), ENNReal.toReal_ofReal r.property.1]

variable {N : ℕ} (hN : 0 < N) (w : ℝ) (hw : 0 < w) (j : Fin (N+1))

noncomputable def linkedNeutralParent (r d : unitInterval) (b : Bool) : Measure (ParentId j) :=
  let P := blockParentMeasure hN j w 1 0 hw.le (by simp) (by simp)
  donorMix r (P b) (donorMix d (P false) (P true))

def linkedHighChance (r d : ℝ) (b : Bool) := (1-r)*(if b then 1 else 0) + r*d

theorem linkedNeutralParent_probability (r d : unitInterval) (b : Bool) :
    IsProbabilityMeasure (linkedNeutralParent hN w hw j r d b) := by
  let P := blockParentMeasure hN j w 1 0 hw.le (by simp) (by simp)
  let (c : Bool) : IsProbabilityMeasure (P c) :=
    blockParentMeasure_probability hN j w 1 0 hw.le (by simp) (by simp) c
  let := donorMix_probability d (P false) (P true)
  exact donorMix_probability r (P b) (donorMix d (P false) (P true))

theorem linkedNeutralParent_singletons (r d : unitInterval) (b : Bool)
    (hj : 0 < j.val) (hk : j.val < N) :
    (∀ a : Fin j.val, (linkedNeutralParent hN w hw j r d b).real {Sum.inr a} =
      linkedHighChance r d b / j.val) ∧
    (∀ a : Fin (N-j.val), (linkedNeutralParent hN w hw j r d b).real {Sum.inl a} =
      (1-linkedHighChance r d b) / ((N-j.val : ℕ) : ℝ)) := by
  let P := blockParentMeasure hN j w 1 0 hw.le (by simp) (by simp)
  let (c : Bool) : IsProbabilityMeasure (P c) :=
    blockParentMeasure_probability hN j w 1 0 hw.le (by simp) (by simp) c
  let := donorMix_probability d (P false) (P true)
  have hm (s : Set (ParentId j)) : (linkedNeutralParent hN w hw j r d b).real s =
      (1-(r : ℝ)) * (P b).real s + (r : ℝ)*((1-(d : ℝ))*(P false).real s + (d : ℝ)*(P true).real s) := by
    change (donorMix r (P b) _).real s = _
    rw [donorMix_real, donorMix_real]
  constructor
  · intro a
    rw [hm]
    simp only [P, blockParentMeasure_high_singleton hN w 1 0 hw.le (by simp) (by simp) j hj hk,
      posteriorHigh_inherited w hw.le j hw hj hk, linkedHighChance]
    cases b <;> simp <;> ring
  · intro a
    rw [hm]
    simp only [P, blockParentMeasure_low_singleton hN w 1 0 hw.le (by simp) (by simp) j hj hk,
      posteriorHigh_inherited w hw.le j hw hj hk, linkedHighChance]
    cases b <;> simp <;> ring

noncomputable def linkedMergerChance (r d : unitInterval) (b c : Bool) : ℝ :=
  ((linkedNeutralParent hN w hw j r d b).prod (linkedNeutralParent hN w hw j r d c)).real
    {z | z.1 = z.2}

theorem linkedMergerChance_eq (r d : unitInterval) (b c : Bool) (hj : 0 < j.val) (hk : j.val < N) :
    linkedMergerChance hN w hw j r d b c =
      linkedHighChance r d b * linkedHighChance r d c / j.val +
      (1-linkedHighChance r d b)*(1-linkedHighChance r d c) / ((N-j.val : ℕ) : ℝ) := by
  let μ := linkedNeutralParent hN w hw j r d b
  let ν := linkedNeutralParent hN w hw j r d c
  let := linkedNeutralParent_probability hN w hw j r d b
  let := linkedNeutralParent_probability hN w hw j r d c
  have hd : (μ.prod ν).real {z | z.1 = z.2} = ∑ a : ParentId j, μ.real {a} * ν.real {a} := by
    simpa only [id_eq, decide_eq_true_eq, Set.ofPred_eq_eq_singleton, Set.ofPred_eq_eq_singleton']
      using (measureReal_prod_state_step μ ν id (fun a d => decide (a = d)) true)
  rw [linkedMergerChance, hd, Fintype.sum_sum_type]
  have hb := linkedNeutralParent_singletons hN w hw j r d b hj hk
  have hc := linkedNeutralParent_singletons hN w hw j r d c hj hk
  simp only [μ, ν, hb.1, hb.2, hc.1, hc.2, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h1 : (j.val : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hj.ne'
  have h2 : ((N-j.val : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.sub_pos_of_lt hk).ne'
  field_simp
  ring

def oppositeParents (j : Fin (N+1)) (b : Bool) : Finset (ParentId j) :=
  if b then univ.map Embedding.inl else univ.map Embedding.inr

noncomputable def linkedSwitchChance (r d : unitInterval) (b : Bool) : ℝ :=
  (linkedNeutralParent hN w hw j r d b).real (oppositeParents j b)

theorem linkedSwitchChance_eq (r d : unitInterval) (b : Bool) (hj : 0 < j.val) (hk : j.val < N) :
    linkedSwitchChance hN w hw j r d b = (r : ℝ) * (if b then 1-(d : ℝ) else (d : ℝ)) := by
  let : IsProbabilityMeasure (linkedNeutralParent hN w hw j r d b) := linkedNeutralParent_probability hN w hw j r d b
  rw [linkedSwitchChance, ← sum_measureReal_singleton]
  have h1 : (j.val : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hj.ne'
  have h2 : ((N-j.val : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.sub_pos_of_lt hk).ne'
  cases b
  · simp only [oppositeParents, Bool.false_eq_true, ite_false, sum_map, Embedding.inr_apply,
      (linkedNeutralParent_singletons hN w hw j r d false hj hk).1, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul, linkedHighChance]
    field_simp
    ring
  · simp only [oppositeParents, ite_true, sum_map, Embedding.inl_apply,
      (linkedNeutralParent_singletons hN w hw j r d true hj hk).2, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul, linkedHighChance]
    field_simp
    ring

theorem scaled_linkedMergerChance (r d : unitInterval) (b c : Bool)
    (hj : 0 < j.val) (hk : j.val < N) :
    (N : ℝ)*linkedMergerChance hN w hw j r d b c =
      linkedHighChance r d b * linkedHighChance r d c / (j.val / (N : ℝ)) +
      (1-linkedHighChance r d b)*(1-linkedHighChance r d c) / (1-j.val / (N : ℝ)) := by
  rw [linkedMergerChance_eq hN w hw j r d b c hj hk, Nat.cast_sub hk.le]
  have h1 : (j.val : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hj.ne'
  have h2 : (N : ℝ) - j.val ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hk.ne')
  have h3 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [show 1-(j.val : ℝ)/N = (N-j.val : ℝ)/N by field_simp]
  field_simp

variable {I : Type*} {F : Filter I} {size : I → ℕ} (hsize : ∀ i, 0 < size i)
  (fitness : I → ℝ) (hfit : ∀ i, 0 < fitness i) (counts : ∀ i, Fin (size i+1))
  (hmid : ∀ i, 0 < (counts i).val) (hpol : ∀ i, (counts i).val < size i)
  (rec donor : I → unitInterval)

include hmid hpol in
theorem tendsto_linkedSwitchChance {x ρ : ℝ}
    (hρ : Tendsto (fun i => (size i : ℝ)*(rec i : ℝ)) F (𝓝 ρ))
    (hd : Tendsto (fun i => (donor i : ℝ)) F (𝓝 x)) (b : Bool) :
    Tendsto (fun i => (size i : ℝ) * linkedSwitchChance (hsize i) (fitness i) (hfit i)
      (counts i) (rec i) (donor i) b) F (𝓝 (ρ * (if b then 1-x else x))) := by
  simp_rw [fun i => linkedSwitchChance_eq (hsize i) (fitness i) (hfit i) (counts i)
    (rec i) (donor i) b (hmid i) (hpol i), ← mul_assoc]
  cases b
  · exact hρ.mul hd
  · exact hρ.mul (tendsto_const_nhds.sub hd)

include hmid hpol in
theorem tendsto_linkedMergerChance {x : ℝ} (hx : 0 < x) (hx' : x < 1)
    (hf : Tendsto (fun i => ((counts i).val : ℝ)/size i) F (𝓝 x))
    (hr : Tendsto (fun i => (rec i : ℝ)) F (𝓝 0))
    {d : ℝ} (hd : Tendsto (fun i => (donor i : ℝ)) F (𝓝 d)) (b c : Bool) :
    Tendsto (fun i => (size i : ℝ)*linkedMergerChance (hsize i) (fitness i) (hfit i)
      (counts i) (rec i) (donor i) b c) F
      (𝓝 (if b=c then if b then 1/x else 1/(1-x) else 0)) := by
  have hl (a : Bool) : Tendsto (fun i => linkedHighChance (rec i) (donor i) a) F
      (𝓝 (if a then (1 : ℝ) else 0)) := by
    unfold linkedHighChance
    convert ((tendsto_const_nhds.sub hr).mul
      (tendsto_const_nhds (x := if a then (1 : ℝ) else 0))).add (hr.mul hd) using 1; simp
  simp_rw [fun i => scaled_linkedMergerChance (hsize i) (fitness i) (hfit i) (counts i)
    (rec i) (donor i) b c (hmid i) (hpol i)]
  have lim := (((hl b).mul (hl c)).div hf hx.ne').add
    ((((tendsto_const_nhds (x := (1 : ℝ))).sub (hl b)).mul ((tendsto_const_nhds (x := (1 : ℝ))).sub (hl c))).div
      (tendsto_const_nhds.sub hf) (sub_ne_zero.mpr hx'.ne'))
  cases b <;> cases c <;> simpa using lim

end Rhone.MarkovChain.TwoTypeAugmented
