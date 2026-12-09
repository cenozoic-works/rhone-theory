/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.Xi.InfinitePath
public import Rhone.Coalescent.ExchangeablePartition.PartitionRateFamilyTransition
public import Rhone.MarkovChain.JumpProcesses.FiniteDimMarkov

/-! # Conditioning on the full past of the infinite Xi process -/

@[expose] public section

namespace Rhone.Coalescent.ExchangeablePartition

open Finset Filter MeasureTheory
open Rhone.MarkovChain Rhone.Coalescent.PartitionRateFamily
open scoped NNReal ENNReal
attribute [local instance] xiPartitionMeasurableSpace xiPartitionDiscreteMeasurableSpace

variable (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ]

/-- Source: schweinsberg2000, sec. 3, Prop. 12, pp. 11–12. -/
@[instance_reducible]
noncomputable def xiPast (s : ℝ≥0) : MeasurableSpace (ℝ≥0 → EInf) :=
  MeasurableSpace.comap (fun p (t : Set.Iic s) => xiProcess Ξ t.val p) inferInstance

/-- Source: schweinsberg2000, sec. 3, Prop. 12, pp. 11–12. -/
theorem xiPast_le (s : ℝ≥0) :
    xiPast Ξ s ≤ (inferInstance : MeasurableSpace (ℝ≥0 → EInf)) :=
  (Measurable.of_eval fun t : Set.Iic s => (xiProcess_correct Ξ).2.1.comp
    ((measurable_const (a := t.val)).prodMk measurable_id)).comap_le

private noncomputable def pastPrefixes (s : ℝ≥0) (p : ℝ≥0 → EInf) (i : ℕ × Set.Iic s) :
    XiPrefixState i.1 :=
  xiPrefixState Ξ i.1 i.2.val p

private theorem xiPast_eq_prefix_comap (s : ℝ≥0) :
    xiPast Ξ s = MeasurableSpace.comap (pastPrefixes Ξ s) inferInstance := by
  unfold xiPast
  apply le_antisymm
  · apply MeasurableSpace.comap_le_comap_of_eq_comp
      (fun (p : ∀ i : ℕ × Set.Iic s, XiPrefixState i.1) (t : Set.Iic s) =>
        infinitePartitionOfObservations (fun n => p (n, t)))
    · exact Measurable.of_eval fun t => measurable_infinitePartitionOfObservations.comp
        (Measurable.of_eval fun n => measurable_pi_apply (n, t))
    · funext p t
      exact (Rhone.Coalescent.infinitePartitionOfObservations_finitePrefixes
        (xiProcess Ξ t.val p)).symm
  · apply MeasurableSpace.comap_le_comap_of_eq_comp
      (fun (p : Set.Iic s → EInf) (i : ℕ × Set.Iic s) => transitionPrefix i.1 (p i.2))
    · exact Measurable.of_eval fun i =>
        (measurable_transitionPrefix i.1).comp (measurable_pi_apply i.2)
    · rfl

/-- Source: schweinsberg2000, sec. 3, Prop. 12, pp. 11–12. -/
theorem measurable_xiPrefixState_xiPast (s : ℝ≥0) (n : ℕ) :
    @Measurable (ℝ≥0 → EInf) (XiPrefixState n) (xiPast Ξ s) _
      (xiPrefixState Ξ n s) := by
  rw [xiPast_eq_prefix_comap]
  have hm : Measurable (fun p : (∀ i : ℕ × Set.Iic s, XiPrefixState i.1) =>
    p (n, (⟨s, le_rfl⟩ : Set.Iic s))) := measurable_pi_apply (n, (⟨s, le_rfl⟩ : Set.Iic s))
  exact hm.comp (comap_measurable (pastPrefixes Ξ s))

private noncomputable def pastCylinders (s : ℝ≥0) : Set (Set (ℝ≥0 → EInf)) :=
  (Set.preimage (pastPrefixes Ξ s)) '' measurableCylinders
    (fun i : ℕ × Set.Iic s => XiPrefixState i.1)

private theorem xiPast_eq_generateFrom (s : ℝ≥0) :
    xiPast Ξ s = MeasurableSpace.generateFrom (pastCylinders Ξ s) := by
  rw [xiPast_eq_prefix_comap, ← generateFrom_measurableCylinders,
    MeasurableSpace.comap_generateFrom]
  rfl

private theorem isPiSystem_pastCylinders (s : ℝ≥0) : IsPiSystem (pastCylinders Ξ s) :=
  isPiSystem_measurableCylinders.comap (pastPrefixes Ξ s)

/-- Source: schweinsberg2000, sec. 3, Prop. 12, pp. 11–12. -/
noncomputable def xiPrefixFuture (n : ℕ) {s u : ℝ≥0} (hsu : s ≤ u)
    (g : XiPrefixState n → ℝ) (p : ℝ≥0 → EInf) : ℝ :=
  ((xiPartitionChain (α := Fin n) Ξ).semigroupChain ((u : ℝ) - s) (sub_nonneg.mpr hsu)).expect
    g (xiPrefixState Ξ n s p)

private theorem setIntegral_xiPrefixFuture_cylinder {s u : ℝ≥0} (hsu : s ≤ u)
    (n : ℕ) (g : XiPrefixState n → ℝ) {B : Set (ℝ≥0 → EInf)}
    (hB : B ∈ pastCylinders Ξ s) :
    (∫ p in B, xiPrefixFuture Ξ n hsu g p ∂xiProcessLaw Ξ) =
      ∫ p in B, g (xiPrefixState Ξ n u p) ∂xiProcessLaw Ξ := by
  classical
  obtain ⟨C, hC, rfl⟩ := hB
  obtain ⟨I, D, _, rfl⟩ := (mem_measurableCylinders C).mp hC
  let J : Finset (Set.Iic s) := I.image Prod.snd
  let e := J.orderIsoOfFin rfl
  let v : Fin (J.card + 1) → ℝ≥0 := Fin.snoc (fun i => (e i).val.val) s
  have hv : Monotone v := by
    intro i j hij
    induction j using Fin.lastCases with
    | cast j =>
      induction i using Fin.lastCases with
      | cast i =>
        simp only [v, Fin.snoc_castSucc]
        exact e.monotone (Fin.castSucc_le_castSucc_iff.mp hij)
      | last => exact (not_le_of_gt (Fin.castSucc_lt_last j) hij).elim
    | last =>
      induction i using Fin.lastCases with
      | cast i =>
        simp only [v, Fin.snoc_castSucc, Fin.snoc_last]
        exact Set.mem_Iic.mp (e i).val.property
      | last => exact le_rfl
  let K := max (I.sup Prod.fst) n
  have hIK (i : I) : i.val.1 ≤ K := (Finset.le_sup i.property).trans (le_max_left _ _)
  let select (i : I) : Fin J.card :=
    e.symm ⟨i.val.2, Finset.mem_image.mpr ⟨i.val, i.property, rfl⟩⟩
  have hselect (i : I) : v (select i).castSucc = i.val.2.val := by
    simp [v, select]
  let obs (z : Fin (J.card + 1) → XiPrefixState K) (i : I) :=
    restrictAlong (Fin.castLEEmb (hIK i)) (z (select i).castSucc)
  let P (p : ℝ≥0 → EInf) (j : Fin (J.card + 1)) := xiPrefixState Ξ K (v j) p
  have he : pastPrefixes Ξ s ⁻¹' cylinder I D = {p | P p ∈ obs ⁻¹' D} := by
    ext p
    change I.restrict (pastPrefixes Ξ s p) ∈ D ↔ obs (P p) ∈ D
    have hp : I.restrict (pastPrefixes Ξ s p) = obs (P p) := by
      funext i
      change xiPrefixState Ξ i.val.1 i.val.2.val p =
        restrictAlong (Fin.castLEEmb (hIK i)) (xiPrefixState Ξ K (v (select i).castSucc) p)
      rw [hselect]
      exact (restrictAlong_transitionPrefix (hIK i) (xiProcess Ξ i.val.2.val p)).symm
    rw [hp]
  let f := restrictAlong (Fin.castLEEmb (le_max_right (I.sup Prod.fst) n))
  have hF (t : ℝ≥0) (p : ℝ≥0 → EInf) : f (xiPrefixState Ξ K t p) = xiPrefixState Ξ n t p :=
    restrictAlong_transitionPrefix (le_max_right (I.sup Prod.fst) n) (xiProcess Ξ t p)
  have hlast : v (Fin.last J.card) = s := Fin.snoc_last _ _
  have hvu : v (Fin.last J.card) ≤ u := by
    rw [hlast]
    exact hsu
  have hPast := (xiPrefixState_hasFDD Ξ K).setIntegral_future_eq v hv u hvu (obs ⁻¹' D) (g ∘ f)
  rw [he]
  have hR := RateChain.Lumps.semigroupChain_lumps
    (xiPartitionChain_lumps_restrictAlong Ξ (Fin.castLEEmb (le_max_right (I.sup Prod.fst) n)))
    ((u : ℝ) - (s : ℝ)) (sub_nonneg.mpr hsu)
  have hE (p : ℝ≥0 → EInf) :
      ((xiPartitionChain (α := Fin K) Ξ).semigroupChain ((u : ℝ) - s) (sub_nonneg.mpr hsu)).expect
          (g ∘ f) (xiPrefixState Ξ K s p) = xiPrefixFuture Ξ n hsu g p := by
    unfold xiPrefixFuture
    rw [congrFun (hR.expect_comp g), Function.comp_apply]
    exact congrArg _ (hF s p)
  simpa only [hlast, Function.comp_apply, hF, hE] using hPast.symm

private theorem integrable_xiPrefix_futureValue (n : ℕ) (t : ℝ≥0) (g : XiPrefixState n → ℝ) :
    Integrable (g ∘ xiPrefixState Ξ n t) (xiProcessLaw Ξ) := by
  have hM := (xiPrefixState_hasFDD Ξ n).measurable t
  have : IsProbabilityMeasure ((xiProcessLaw Ξ).map (xiPrefixState Ξ n t)) :=
    (Measure.isProbabilityMeasure_map_iff hM.aemeasurable).mpr inferInstance
  exact Integrable.of_finite.comp_measurable hM

/-- Source: schweinsberg2000, sec. 3, Prop. 12, pp. 11–12. -/
theorem setIntegral_xiPrefixFuture {s u : ℝ≥0} (hsu : s ≤ u)
    (n : ℕ) (g : XiPrefixState n → ℝ) {B : Set (ℝ≥0 → EInf)}
    (hB : MeasurableSet[xiPast Ξ s] B) :
    (∫ p in B, xiPrefixFuture Ξ n hsu g p ∂xiProcessLaw Ξ) =
      ∫ p in B, g (xiPrefixState Ξ n u p) ∂xiProcessLaw Ξ := by
  have hi : Integrable (xiPrefixFuture Ξ n hsu g) (xiProcessLaw Ξ) :=
    integrable_xiPrefix_futureValue Ξ n s _
  have hj : Integrable (fun p => g (xiPrefixState Ξ n u p)) (xiProcessLaw Ξ) :=
    integrable_xiPrefix_futureValue Ξ n u g
  have hUniv : (∫ p, xiPrefixFuture Ξ n hsu g p ∂xiProcessLaw Ξ) =
      ∫ p, g (xiPrefixState Ξ n u p) ∂xiProcessLaw Ξ := by
    have h := setIntegral_xiPrefixFuture_cylinder Ξ hsu n g (B := Set.univ)
      ⟨Set.univ, univ_mem_measurableCylinders _, Set.preimage_univ⟩
    simpa only [Measure.restrict_univ] using h
  induction B, hB using MeasurableSpace.induction_on_inter
      (xiPast_eq_generateFrom Ξ s) (isPiSystem_pastCylinders Ξ s) with
  | empty => simp
  | basic B h => exact setIntegral_xiPrefixFuture_cylinder Ξ hsu n g h
  | compl B hm ih =>
    have hm' := (xiPast_le Ξ s) _ hm
    rw [setIntegral_compl hm' hi, setIntegral_compl hm' hj, hUniv, ih]
  | iUnion B hd hm ih =>
    have hs (i : ℕ) := (xiPast_le Ξ s) _ (hm i)
    rw [integral_iUnion hs hd hi.integrableOn, integral_iUnion hs hd hj.integrableOn]
    exact tsum_congr ih

/-- Source: schweinsberg2000, sec. 3, Prop. 12, pp. 11–12. -/
theorem condExp_xiPrefixState_future {s u : ℝ≥0} (hsu : s ≤ u)
    (n : ℕ) (g : XiPrefixState n → ℝ) :
    (xiProcessLaw Ξ)[(fun p => g (xiPrefixState Ξ n u p)) | xiPast Ξ s] =ᵐ[xiProcessLaw Ξ]
      xiPrefixFuture Ξ n hsu g := by
  have hi : Integrable (xiPrefixFuture Ξ n hsu g) (xiProcessLaw Ξ) :=
    integrable_xiPrefix_futureValue Ξ n s _
  have hj : Integrable (fun p => g (xiPrefixState Ξ n u p)) (xiProcessLaw Ξ) :=
    integrable_xiPrefix_futureValue Ξ n u g
  symm
  apply ae_eq_condExp_of_forall_setIntegral_eq (xiPast_le Ξ s) hj
  · exact fun _ _ _ => hi.integrableOn
  · exact fun _ hs _ => setIntegral_xiPrefixFuture Ξ hsu n g hs
  · exact ((Measurable.of_discrete (f := fun y =>
        ((xiPartitionChain (α := Fin n) Ξ).semigroupChain ((u : ℝ) - s)
          (sub_nonneg.mpr hsu)).expect g y)).comp
      (measurable_xiPrefixState_xiPast Ξ s n)).aestronglyMeasurable

end Rhone.Coalescent.ExchangeablePartition
