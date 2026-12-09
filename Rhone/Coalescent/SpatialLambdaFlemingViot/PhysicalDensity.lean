/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.SpatialLambdaFlemingViot.PhysicalProfile

/-! # A pointwise biallelic profile and its intrinsic site–type measure -/

@[expose] public section

open MeasureTheory MeasureTheory.Measure ProbabilityTheory
open scoped ENNReal

namespace Rhone.Probability.SpatialLambda

variable {X : Type*} [MeasurableSpace X]

noncomputable def profileJointMeasure (μ : Measure X) (p : X → ℝ) : Measure (X × Bool) :=
  ((μ.withDensity (fun x ↦ ENNReal.ofReal (p x))).map (fun x ↦ (x,true))) +
  ((μ.withDensity (fun x ↦ ENNReal.ofReal (1 - p x))).map (fun x ↦ (x,false)))

theorem profileJointMeasure_marginal (μ : Measure X) (p : X → ℝ)
    (hp : Measurable p) (h01 : ∀ x, p x ∈ Set.Icc 0 1) :
    (profileJointMeasure μ p).map Prod.fst = μ := by
  have hm (b : Bool) : Measurable (fun x : X ↦ (x,b)) := measurable_id.prodMk measurable_const
  unfold profileJointMeasure
  rw [Measure.map_add _ _ measurable_fst, Measure.map_map measurable_fst (hm true),
    Measure.map_map measurable_fst (hm false)]
  change (μ.withDensity _).map id + (μ.withDensity _).map id = μ
  have hd : Measurable (fun x : X ↦ 1 - p x) := measurable_const.sub hp
  rw [Measure.map_id, Measure.map_id, ← withDensity_add_right _ hd.ennreal_ofReal]
  have h : (fun x ↦ ENNReal.ofReal (p x)) + (fun x ↦ ENNReal.ofReal (1 - p x)) =
      (fun _ : X ↦ (1 : ℝ≥0∞)) := by
    funext x
    change ENNReal.ofReal (p x) + ENNReal.ofReal (1 - p x) = 1
    rw [← ENNReal.ofReal_add (h01 x).1 (sub_nonneg.mpr (h01 x).2), add_sub_cancel, ENNReal.ofReal_one]
  rw [h]
  exact withDensity_one

noncomputable def physicalProfileOfDensity (μ : Measure X) (p : X → ℝ)
    (hp : Measurable p) (h01 : ∀ x, p x ∈ Set.Icc 0 1) : PhysicalProfile μ :=
  ⟨profileJointMeasure μ p, profileJointMeasure_marginal μ p hp h01⟩

theorem profileJointMeasure_apply (μ : Measure X) (p : X → ℝ)
    {A : Set (X × Bool)} (hA : MeasurableSet A) :
    profileJointMeasure μ p A =
      (∫⁻ x in (fun x : X ↦ (x,true)) ⁻¹' A, ENNReal.ofReal (p x) ∂μ) +
      ∫⁻ x in (fun x : X ↦ (x,false)) ⁻¹' A, ENNReal.ofReal (1 - p x) ∂μ := by
  have hm (b : Bool) : Measurable (fun x : X ↦ (x,b)) := measurable_id.prodMk measurable_const
  rw [profileJointMeasure, Measure.add_apply, Measure.map_apply (hm true) hA,
    Measure.map_apply (hm false) hA, withDensity_apply _ (hm true hA), withDensity_apply _ (hm false hA)]

theorem measurable_profileJointMeasure {A : Type*} [MeasurableSpace A] (μ : Measure X) [SFinite μ]
    {p : A → X → ℝ} (hp : Measurable (Function.uncurry p)) :
    Measurable (fun a ↦ profileJointMeasure μ (p a)) := by
  apply Measure.measurable_of_measurable_coe
  intro D hD
  simp_rw [profileJointMeasure_apply μ _ hD]
  exact hp.ennreal_ofReal.lintegral_prod_right.add
    (measurable_const.sub hp).ennreal_ofReal.lintegral_prod_right

theorem measurable_physicalProfileOfDensity {A : Type*} [MeasurableSpace A] (μ : Measure X) [SFinite μ]
    {p : A → X → ℝ} (hp : Measurable (Function.uncurry p))
    (hm : ∀ a, Measurable (p a)) (h01 : ∀ a x, p a x ∈ Set.Icc 0 1) :
    Measurable (fun a ↦ physicalProfileOfDensity μ (p a) (hm a) (h01 a)) :=
  (measurable_profileJointMeasure μ hp).subtype_mk

variable [PseudoMetricSpace X] [BorelSpace X] [SecondCountableTopology X]

private def densityAllele (p : X → ℝ) (b : Bool) (x : X) : ℝ :=
  if b then p x else 1 - p x

omit [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] in
private theorem densityAllele_update (p : X → ℝ) (e : EventSpec X) (b c : Bool) (x : X) :
    densityAllele (update p e b) c x =
      (1 - hit e x) * densityAllele p c x + hit e x * (if c = b then 1 else 0) := by
  cases b <;> cases c <;> simp [densityAllele, update] <;> ring

omit [SecondCountableTopology X] in
private theorem lintegral_densityAllele_update (μ : Measure X) (p : X → ℝ)
    (hp : Measurable p) (h01 : ∀ x, p x ∈ Set.Icc 0 1)
    (e : EventSpec X) (b c : Bool) (D : Set X) (hD : MeasurableSet D) :
    (∫⁻ x in D, ENNReal.ofReal (densityAllele (update p e b) c x) ∂μ) =
      (∫⁻ x in D ∩ (eventBall e)ᶜ, ENNReal.ofReal (densityAllele p c x) ∂μ) +
      ENNReal.ofReal (1 - e.2.2.val) *
        (∫⁻ x in D ∩ eventBall e, ENNReal.ofReal (densityAllele p c x) ∂μ) +
      ENNReal.ofReal e.2.2.val * (if c = b then μ (D ∩ eventBall e) else 0) := by
  let B := eventBall e
  have hB : MeasurableSet B := measurableSet_eventBall e
  have hsplit := lintegral_inter_add_sdiff (μ := μ)
    (fun x ↦ ENNReal.ofReal (densityAllele (update p e b) c x)) D hB
  rw [Set.sdiff_eq] at hsplit
  rw [← hsplit]
  have hout :
      (∫⁻ x in D ∩ Bᶜ, ENNReal.ofReal (densityAllele (update p e b) c x) ∂μ) =
        ∫⁻ x in D ∩ Bᶜ, ENNReal.ofReal (densityAllele p c x) ∂μ := by
    apply setLIntegral_congr_fun (hD.inter hB.compl)
    intro x hx
    have hx0 : hit e x = 0 := by simp [hit, show x ∉ eventBall e from hx.2]
    dsimp only
    rw [densityAllele_update, hx0]
    simp
  have hin :
      (∫⁻ x in D ∩ B, ENNReal.ofReal (densityAllele (update p e b) c x) ∂μ) =
        ∫⁻ x in D ∩ B, ENNReal.ofReal (1 - e.2.2.val) * ENNReal.ofReal (densityAllele p c x) +
          ENNReal.ofReal e.2.2.val * (if c = b then 1 else 0) ∂μ := by
    apply setLIntegral_congr_fun (hD.inter hB)
    intro x hx
    have hx1 : hit e x = e.2.2.val := by simp [hit, show x ∈ eventBall e from hx.2]
    have hc0 : 0 ≤ densityAllele p c x := by
      cases c
      · exact sub_nonneg.mpr (h01 x).2
      · exact (h01 x).1
    have hmul0 : 0 ≤ e.2.2.val * (if c = b then 1 else 0) :=
      mul_nonneg e.2.2.property.1 (by split <;> norm_num)
    dsimp only
    rw [densityAllele_update, hx1, ENNReal.ofReal_add
      (mul_nonneg (sub_nonneg.mpr e.2.2.property.2) hc0) hmul0,
      ENNReal.ofReal_mul (sub_nonneg.mpr e.2.2.property.2),
      ENNReal.ofReal_mul e.2.2.property.1]
    by_cases h : c = b <;> simp [h]
  have hmp : Measurable (fun x ↦ ENNReal.ofReal (densityAllele p c x)) := by
    cases c
    · exact (show Measurable (fun x ↦ 1 - p x) from measurable_const.sub hp).ennreal_ofReal
    · exact hp.ennreal_ofReal
  change (∫⁻ x in D ∩ B, ENNReal.ofReal (densityAllele (update p e b) c x) ∂μ) +
      (∫⁻ x in D ∩ Bᶜ, ENNReal.ofReal (densityAllele (update p e b) c x) ∂μ) = _
  rw [hin, hout, lintegral_add_left (hmp.const_mul _), lintegral_const_mul _ hmp, lintegral_const,
    Measure.restrict_apply_univ]
  by_cases h : c = b <;> simp [h, B, add_assoc, add_left_comm, add_comm]

omit [SecondCountableTopology X] in
theorem profileJointMeasure_update (μ : Measure X) (p : X → ℝ)
    (hp : Measurable p) (h01 : ∀ x, p x ∈ Set.Icc 0 1) (e : EventSpec X) (b : Bool) :
    profileJointMeasure μ (update p e b) =
      physicalUpdateMeasure μ (physicalProfileOfDensity μ p hp h01) e b := by
  ext A hA
  let S (c : Bool) := (fun x : X ↦ (x,c)) ⁻¹' A
  let B := eventBall e
  have hm (c : Bool) : Measurable (fun x : X ↦ (x,c)) := measurable_id.prodMk measurable_const
  have hs (c : Bool) : MeasurableSet (S c) := hm c hA
  have hB : MeasurableSet B := measurableSet_eventBall e
  have hP (D : Set (X × Bool)) (hD : MeasurableSet D) :
      (physicalProfileOfDensity μ p hp h01).val D =
        (∫⁻ x in (fun x : X ↦ (x,true)) ⁻¹' D, ENNReal.ofReal (p x) ∂μ) +
        ∫⁻ x in (fun x : X ↦ (x,false)) ⁻¹' D, ENNReal.ofReal (1 - p x) ∂μ := by
    exact profileJointMeasure_apply μ p hD
  rw [profileJointMeasure_apply μ _ hA, physicalUpdateMeasure, Measure.add_apply, Measure.add_apply,
    Measure.smul_apply, Measure.smul_apply, smul_eq_mul, smul_eq_mul,
    Measure.restrict_apply hA, Measure.restrict_apply hA,
    Measure.map_apply (hm b) hA, Measure.restrict_apply (hm b hA),
    hP _ (hA.inter (measurable_fst hB).compl), hP _ (hA.inter (measurable_fst hB))]
  change
    (∫⁻ x in S true, ENNReal.ofReal (densityAllele (update p e b) true x) ∂μ) +
      (∫⁻ x in S false, ENNReal.ofReal (densityAllele (update p e b) false x) ∂μ) =
    (∫⁻ x in S true ∩ Bᶜ, ENNReal.ofReal (densityAllele p true x) ∂μ) +
      (∫⁻ x in S false ∩ Bᶜ, ENNReal.ofReal (densityAllele p false x) ∂μ) +
      ENNReal.ofReal (1 - e.2.2.val) *
        ((∫⁻ x in S true ∩ B, ENNReal.ofReal (densityAllele p true x) ∂μ) +
          (∫⁻ x in S false ∩ B, ENNReal.ofReal (densityAllele p false x) ∂μ)) +
      ENNReal.ofReal e.2.2.val * μ (S b ∩ B)
  rw [lintegral_densityAllele_update μ p hp h01 e b true (S true) (hs true),
    lintegral_densityAllele_update μ p hp h01 e b false (S false) (hs false), mul_add]
  cases b <;> simp [B, Set.inter_comm, add_assoc, add_comm, add_left_comm]

variable (μ : Measure X) [IsFiniteMeasure μ] [IsOpenPosMeasure μ]

omit [IsOpenPosMeasure μ] in
theorem physicalParent_type_ofDensity (p : X → ℝ) (hp : Measurable p)
    (h01 : ∀ x, p x ∈ Set.Icc 0 1) (e : EventSpec X) (b : Bool) :
    ((physicalParent μ (physicalProfileOfDensity μ p hp h01,e)).map Prod.snd) {b} =
      ∫⁻ z, ENNReal.ofReal (parentAlleleMass p (e,z) b) ∂parentKernel μ e := by
  let D : Set (X × Bool) := Prod.snd ⁻¹' {b}
  let H : Set (X × Bool) := Prod.fst ⁻¹' eventBall e
  have hD : MeasurableSet D := measurable_snd (measurableSet_singleton b)
  have hH : MeasurableSet H := measurable_fst (measurableSet_eventBall e)
  rw [Measure.map_apply measurable_snd (measurableSet_singleton b), parentKernel_apply, lintegral_smul_measure]
  change (((μ (eventBall e))⁻¹) • (profileJointMeasure μ p).restrict H) D = _
  rw [Measure.smul_apply, Measure.restrict_apply hD, profileJointMeasure_apply μ p (hD.inter hH)]
  have hl (i : Bool) : (fun x : X ↦ (x,i)) ⁻¹' (D ∩ H) =
      if i = b then eventBall e else ∅ := by
    ext x
    by_cases hi : i = b <;> simp [D, H, hi]
  rw [hl true, hl false]
  cases b <;> simp [parentAlleleMass, smul_eq_mul]

omit [SecondCountableTopology X] [IsFiniteMeasure μ] [IsOpenPosMeasure μ] in
theorem physicalProfileOfDensity_update (p : X → ℝ) (hp : Measurable p)
    (h01 : ∀ x, p x ∈ Set.Icc 0 1) (e : EventSpec X) (b : Bool)
    (hm : Measurable (update p e b)) :
    physicalProfileOfDensity μ (update p e b) hm (update_mem p h01 e b) =
      physicalUpdate μ (physicalProfileOfDensity μ p hp h01) e b :=
  Subtype.ext (profileJointMeasure_update μ p hp h01 e b)

end Rhone.Probability.SpatialLambda
