/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.Xi.Annular.CoupledPrefix
public import Rhone.Coalescent.Xi.Annular.MarkSelection
public import Rhone.Coalescent.Xi.Annular.ZeroClock
public import Rhone.Probability.PoissonGeneratingFunction
public import Mathlib.MeasureTheory.Constructions.Pi

/-! # Independent finite annulus and binary clock input arrays -/

@[expose] public section

noncomputable section

namespace Rhone.Coalescent.ExchangeablePartition

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
abbrev XiAnnularMeshSource (M n : ℕ) := Fin M ⊕ xiBinaryPairs n

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
def xiAnnularBinaryPairIndex {n : ℕ} (p : xiBinaryPairs n) : ℕ × ℕ :=
  (p.val.1.val, p.val.2.val)

private theorem xiAnnularBinaryPairIndex_injective (n : ℕ) :
    Function.Injective (xiAnnularBinaryPairIndex (n := n)) := by
  intro a b h
  exact Subtype.ext (Prod.ext (Fin.ext (congrArg Prod.fst h)) (Fin.ext (congrArg Prod.snd h)))

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
def xiAnnularMeshSourceInput {M n : ℕ} (u : XiAnnularGraphicalInput) :
    XiAnnularMeshSource M n → XiAnnularClockInput
  | .inl m => u.1 m.val
  | .inr p => (u.2 (xiAnnularBinaryPairIndex p),
      fun _ => xiBinaryColour (xiAnnularBinaryPairIndex p).1 (xiAnnularBinaryPairIndex p).2)

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
def xiAnnularMeshSourceRate (Ξ : Measure RankedMass) (κ : ℝ≥0) {M n : ℕ} :
    XiAnnularMeshSource M n → ℝ≥0
  | .inl m => xiPaintboxEventRate (xiAnnularPainting Ξ m.val)
  | .inr _ => κ

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
def xiAnnularMeshSourceColourLaw (Ξ : Measure RankedMass) {M n : ℕ} :
    XiAnnularMeshSource M n → Measure (ℕ → ℕ)
  | .inl m =>
    let Ξm := xiAnnularPainting Ξ m.val
    let r := xiPaintboxEventRate Ξm
    if r = 0 then Measure.dirac (fun _ => 0) else xiGenerationColourLaw Ξm r⁻¹
  | .inr p =>
    Measure.dirac (xiBinaryColour (xiAnnularBinaryPairIndex p).1 (xiAnnularBinaryPairIndex p).2)

instance (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ] {M n : ℕ}
    (i : XiAnnularMeshSource M n) : IsProbabilityMeasure (xiAnnularMeshSourceColourLaw Ξ i) := by
  cases i with
  | inr _ => exact inferInstanceAs (IsProbabilityMeasure (Measure.dirac _))
  | inl m =>
    simp only [xiAnnularMeshSourceColourLaw]
    split
    · infer_instance
    · rename_i hr
      have hfin := xiAnnularPainting_eventIntensity_ne_top Ξ m.val
      have h₀ : xiEventIntensityMeasure (xiAnnularPainting Ξ m.val) Set.univ ≠ 0 := by
        intro he
        exact hr (by simp [xiPaintboxEventRate, he])
      exact xiGenerationColourLaw_isProbabilityMeasure _ _
        (xiPaintboxEventRate_inv_mul_intensity _ h₀ hfin).le

private theorem annularSourceCoordinates_map (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ]
    (κ : ℝ≥0) (M n : ℕ) :
    (xiAnnularGraphicalInputLaw Ξ κ).map (xiAnnularMeshSourceInput (M := M) (n := n)) =
      Measure.pi (fun i : XiAnnularMeshSource M n =>
        (poissonClockLawWithZero (xiAnnularMeshSourceRate Ξ κ i)).prod
          (Measure.infinitePi (fun _ : ℕ => xiAnnularMeshSourceColourLaw Ξ i))) := by
  let C := (ℝ≥0 → ℕ)
  let B := (ℕ → ℕ → ℕ)
  let I := xiBinaryPairs n
  let f (x : ℕ → XiAnnularClockInput) (m : Fin M) := x m.val
  let g (x : (ℕ × ℕ) → C) (p : I) := x (xiAnnularBinaryPairIndex p)
  let h (x : I → C) (p : I) : XiAnnularClockInput :=
    (x p, fun _ => xiBinaryColour (xiAnnularBinaryPairIndex p).1 (xiAnnularBinaryPairIndex p).2)
  have hf : Measurable f := Measurable.of_eval fun m => measurable_pi_apply m.val
  have hg : Measurable g := Measurable.of_eval fun p =>
    measurable_pi_apply (xiAnnularBinaryPairIndex p)
  have hh : Measurable h := Measurable.of_eval fun p =>
    (measurable_pi_apply p).prodMk measurable_const
  let e := (MeasurableEquiv.sumPiEquivProdPi
    (fun _ : XiAnnularMeshSource M n => (C × B))).symm
  have he : xiAnnularMeshSourceInput (M := M) (n := n) = e ∘ (Prod.map f (h ∘ g)) := by
    funext u i
    cases i <;> rfl
  have hLeft : (xiIndependentAnnularClockLaw Ξ).map f =
      Measure.pi (fun m : Fin M => xiAnnularClockLaw Ξ m.val) := by
    unfold xiIndependentAnnularClockLaw
    rw [show Measure.map f (Measure.infinitePi (xiAnnularClockLaw Ξ)) = _ from
      infinitePi_map_injective_selection _ Fin.val Fin.val_injective, Measure.infinitePi_eq_pi]
  have hRight : (Measure.infinitePi (fun _ : ℕ × ℕ => poissonClockLawWithZero κ)).map (h ∘ g) =
      Measure.pi (fun i : I => (poissonClockLawWithZero κ).prod
        (Measure.dirac (fun _ => xiBinaryColour
          (xiAnnularBinaryPairIndex i).1 (xiAnnularBinaryPairIndex i).2))) := by
    rw [← Measure.map_map hh hg,
      show Measure.map g (Measure.infinitePi (fun _ : ℕ × ℕ => poissonClockLawWithZero κ)) = _ from
        infinitePi_map_injective_selection _ xiAnnularBinaryPairIndex
          (xiAnnularBinaryPairIndex_injective n)]
    let H (i : I) (c : C) : XiAnnularClockInput :=
      (c, fun _ => xiBinaryColour (xiAnnularBinaryPairIndex i).1 (xiAnnularBinaryPairIndex i).2)
    have hH (i : I) : Measurable (H i) := measurable_id.prodMk measurable_const
    change (Measure.infinitePi (fun _ : I => poissonClockLawWithZero κ)).map
      (fun x i => H i (x i)) = _
    rw [Measure.infinitePi_map_pi _ hH, Measure.infinitePi_eq_pi]
    apply congrArg Measure.pi
    funext i
    change (poissonClockLawWithZero κ).map (fun c => (c, _)) = _
    exact (Measure.prod_dirac (μ := poissonClockLawWithZero κ) _).symm
  let _ : IsProbabilityMeasure (xiIndependentAnnularClockLaw Ξ) := by
    unfold xiIndependentAnnularClockLaw
    infer_instance
  change ((xiIndependentAnnularClockLaw Ξ).prod
      (Measure.infinitePi (fun _ : ℕ × ℕ => poissonClockLawWithZero κ))).map _ = _
  rw [he, ← Measure.map_map e.measurable (hf.prodMap (hh.comp hg)),
    ← Measure.map_prod_map _ _ hf (hh.comp hg), hLeft, hRight]
  let K (i : XiAnnularMeshSource M n) :=
    (poissonClockLawWithZero (xiAnnularMeshSourceRate Ξ κ i)).prod
      (Measure.infinitePi (fun _ : ℕ => xiAnnularMeshSourceColourLaw Ξ i))
  have ha (m : Fin M) : xiAnnularClockLaw Ξ m.val = K (.inl m) := by
    simp only [K, xiAnnularClockLaw, poissonClockLawWithZero, xiAnnularMeshSourceRate,
      xiAnnularMeshSourceColourLaw]
    by_cases hr : xiPaintboxEventRate (xiAnnularPainting Ξ m.val) = 0
    · simp [hr, Measure.infinitePi_dirac, Measure.dirac_prod_dirac]
    · simp [hr, xiGenerationColourStream]
  have hb (i : I) :
      (poissonClockLawWithZero κ).prod
        (Measure.dirac (fun _ => xiBinaryColour
          (xiAnnularBinaryPairIndex i).1 (xiAnnularBinaryPairIndex i).2)) =
      K (.inr i) := by
    simp only [K, xiAnnularMeshSourceRate, xiAnnularMeshSourceColourLaw, Measure.infinitePi_dirac]
  simp_rw [ha, hb]
  exact (measurePreserving_sumPiEquivProdPi_symm K).map_eq

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
def xiAnnularMeshArray {M n k : ℕ} (u : XiAnnularGraphicalInput) (t : Fin k → ℝ≥0)
    (j : Fin k) (i : XiAnnularMeshSource M n) : ℕ :=
  poissonCountDelta (fun a => poissonClockRightContinuous (xiAnnularMeshSourceInput u i).1 (t a)) j

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
theorem xiAnnularMeshArray_map_colours (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ]
    (κ : ℝ≥0) (M n : ℕ) {k : ℕ} (t : Fin k → ℝ≥0) (ht : Monotone t) :
    (xiAnnularGraphicalInputLaw Ξ κ).map (fun u =>
      (xiAnnularMeshArray u t,
        fun i : XiAnnularMeshSource M n => (xiAnnularMeshSourceInput u i).2)) =
      (Measure.pi (fun j => Measure.pi (fun i : XiAnnularMeshSource M n =>
        poissonMeasure
          (xiAnnularMeshSourceRate Ξ κ i * xiPoissonObservationIntervals t ht j)))).prod
      (Measure.infinitePi fun i => Measure.infinitePi fun _ : ℕ =>
        xiAnnularMeshSourceColourLaw Ξ i) := by
  let I := XiAnnularMeshSource M n
  let D := ℝ≥0 → ℕ
  let B := ℕ → ℕ → ℕ
  let r := xiAnnularMeshSourceRate Ξ κ (M := M) (n := n)
  let μ (i : I) := Measure.infinitePi (fun _ : ℕ => xiAnnularMeshSourceColourLaw Ξ i)
  let Z (i : I) (j : Fin k) := poissonMeasure (r i * xiPoissonObservationIntervals t ht j)
  let a : (I → D × B) ≃ᵐ ((I → D) × (I → B)) :=
    MeasurableEquiv.arrowProdEquivProdArrow D B I
  let f (x : I → D) (i : I) := poissonCountDelta
    (fun j => poissonClockRightContinuous (x i) (t j))
  let g (x : I → Fin k → ℕ) (j : Fin k) (i : I) := x i j
  have hfm : Measurable (fun (z : D) =>
      poissonCountDelta (fun j => poissonClockRightContinuous z (t j))) :=
    (measurable_of_countable (poissonCountDelta (k := k))).comp
      (Measurable.of_eval fun j => (measurable_pi_apply (t j)).comp
        measurable_poissonClockRightContinuous)
  have hf : Measurable f := Measurable.of_eval fun i => hfm.comp (measurable_pi_apply i)
  have hg : Measurable g := Measurable.of_eval fun j =>
    Measurable.of_eval fun i => (measurable_pi_apply j).comp (measurable_pi_apply i)
  have hS : Measurable (xiAnnularMeshSourceInput (M := M) (n := n)) := by
    apply Measurable.of_eval
    intro i
    cases i
    · exact (measurable_pi_apply _).comp measurable_fst
    · exact ((measurable_pi_apply _).comp measurable_snd).prodMk measurable_const
  let P := xiAnnularGraphicalInputLaw Ξ κ
  change P.map (Prod.map (g ∘ f) id ∘ a ∘ xiAnnularMeshSourceInput) = _
  rw [show Prod.map (g ∘ f) id ∘ a ∘ xiAnnularMeshSourceInput =
      (Prod.map g id) ∘ (Prod.map f id) ∘ a ∘ xiAnnularMeshSourceInput from rfl,
    ← Measure.map_map (hg.prodMap measurable_id)
      ((hf.prodMap measurable_id).comp (a.measurable.comp hS)),
    ← Measure.map_map (hf.prodMap measurable_id) (a.measurable.comp hS),
    ← Measure.map_map a.measurable hS, annularSourceCoordinates_map Ξ κ M n,
    (measurePreserving_arrowProdEquivProdArrow D B I
      (fun i => poissonClockLawWithZero (r i)) μ).map_eq,
    ← Measure.map_prod_map _ _ hf measurable_id, Measure.map_id]
  have hF : (Measure.pi (fun i => poissonClockLawWithZero (r i))).map f =
      Measure.infinitePi (fun i => Measure.infinitePi (Z i)) := by
    rw [← Measure.infinitePi_eq_pi]
    unfold f
    rw [Measure.infinitePi_map_pi _ (fun _ => hfm)]
    apply congrArg Measure.infinitePi
    funext i
    exact poissonClockLawWithZero_map_increments (r i) t ht
  rw [hF, ← Measure.map_prod_map _ _ hg measurable_id, Measure.map_id,
    show (Measure.infinitePi (fun i => Measure.infinitePi (Z i))).map g = _ from
      infinitePi_map_transpose Z]
  rw [Measure.infinitePi_eq_pi, Measure.infinitePi_eq_pi (μ := μ)]
  congr 1
  apply congrArg Measure.pi
  funext j
  exact Measure.infinitePi_eq_pi _

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
theorem xiAnnularMeshSource_ae_start_zero (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ]
    (κ : ℝ≥0) (M n : ℕ) :
    ∀ᵐ u ∂xiAnnularGraphicalInputLaw Ξ κ, ∀ i : XiAnnularMeshSource M n,
      poissonClockRightContinuous (xiAnnularMeshSourceInput u i).1 0 = 0 := by
  let I := XiAnnularMeshSource M n
  let r : I → ℝ≥0 := xiAnnularMeshSourceRate Ξ κ
  let μ (i : I) := Measure.infinitePi (fun _ : ℕ => xiAnnularMeshSourceColourLaw Ξ i)
  let K (i : I) := (poissonClockLawWithZero (r i)).prod (μ i)
  let S := xiAnnularMeshSourceInput (M := M) (n := n)
  have hS : Measurable S := by
    apply Measurable.of_eval
    intro i
    cases i
    · exact (measurable_pi_apply _).comp measurable_fst
    · exact ((measurable_pi_apply _).comp measurable_snd).prodMk measurable_const
  let P := xiAnnularGraphicalInputLaw Ξ κ
  apply ae_all_iff.mpr
  intro i
  let f (u : XiAnnularGraphicalInput) := poissonClockRightContinuous (S u i).1 0
  have hf : Measurable f := by
    have h := (measurable_pi_apply i).comp hS
    exact ((measurable_pi_apply (0 : ℝ≥0)).comp measurable_poissonClockRightContinuous).comp
      (measurable_fst.comp h)
  have he : P.map f = Measure.dirac 0 := by
    let g (z : ℝ≥0 → ℕ) := poissonClockRightContinuous z 0
    have hg : Measurable g :=
      (measurable_pi_apply (0 : ℝ≥0)).comp measurable_poissonClockRightContinuous
    change P.map (g ∘ Prod.fst ∘ (fun z : I → XiAnnularClockInput => z i) ∘ S) = _
    rw [← Measure.map_map hg
      (measurable_fst.comp ((measurable_pi_apply i).comp hS)),
      ← Measure.map_map measurable_fst ((measurable_pi_apply i).comp hS),
      ← Measure.map_map (measurable_pi_apply i) hS, annularSourceCoordinates_map Ξ κ M n]
    change (((Measure.pi K).map (fun z => z i)).map Prod.fst).map g = _
    rw [(measurePreserving_eval K i).map_eq]
    change (((poissonClockLawWithZero (r i)).prod (μ i)).map Prod.fst).map g = _
    rw [Measure.map_fst_prod, measure_univ, one_smul,
      show (poissonClockLawWithZero (r i)).map g = _ from poissonClockLawWithZero_map_count_at _ _,
      mul_zero, Rhone.Probability.poissonMeasure_zero_eq_dirac]
  change ∀ᵐ u ∂P, f u = 0
  apply (ae_map_iff hf.aemeasurable (measurableSet_singleton 0)).mp
  rw [he, ae_dirac_eq]
  exact rfl

end Rhone.Coalescent.ExchangeablePartition
