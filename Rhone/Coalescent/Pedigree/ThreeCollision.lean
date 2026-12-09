/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.Pedigree.AnnealedStep

/-! # Exact first-generation merger probabilities for three Mendelian lineages -/

@[expose] public section

namespace Rhone.Coalescent.PedigreeConditioning

open MeasureTheory

private theorem uniformFun_real_constant {K V : Type*} [Fintype K] [DecidableEq K]
    [Fintype V] [Nonempty V] [MeasurableSpace V] [DiscreteMeasurableSpace V] (k : K) :
    (PMF.uniformOfFintype (K → V)).toMeasure.real {z | ∀ j, z j = z k} =
      (Fintype.card V : ℝ) / (Fintype.card V : ℝ) ^ Fintype.card K := by
  classical
  let S : Set (K → V) := {z | ∀ j, z j = z k}
  let : Fintype S := Fintype.ofFinite S
  let e : S ≃ V :=
    { toFun := fun z => z.val k
      invFun := fun v => ⟨fun _ => v, fun _ => rfl⟩
      left_inv := fun z => Subtype.ext (funext fun j => (z.property j).symm)
      right_inv := fun _ => rfl }
  change (PMF.uniformOfFintype (K → V)).toMeasure.real S = _
  rw [measureReal_def, PMF.toMeasure_uniformOfFintype_apply S MeasurableSet.of_discrete,
    ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast,
    Fintype.card_congr e, Fintype.card_fun, Nat.cast_pow]

variable {I A : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
  [MeasurableSpace I] [DiscreteMeasurableSpace I]

theorem annealedMendelSampleStepLaw_real_same_pair_of_distinct
    (x : A → GeneSlot I) {a b : A} (hslots : x a ≠ x b) :
    (annealedMendelSampleStepLaw x).real {z | z a = z b} =
      1 / (2 * (Fintype.card I : ℝ)) := by
  classical
  let g : Fin 2 → A := Fin.cons a (fun _ => b)
  have hg : Function.Injective (x ∘ g) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [g, Ne.symm hslots]
  let E : Set (Fin 2 → GeneSlot I) := {z | ∀ j, z j = z 0}
  let R (z : A → GeneSlot I) := z ∘ g
  have hE : R ⁻¹' E = {z | z a = z b} := by
    ext z
    simp [R, E, g, Fin.forall_fin_two, eq_comm]
  have hMap : (annealedMendelSampleStepLaw x).map R = annealedMendelSampleStepLaw (x ∘ g) :=
    map_annealedMendelSampleStepLaw_restrict x g
  have hR : Measurable R := Measurable.of_eval fun a => measurable_pi_apply (g a)
  rw [← hE, ← map_measureReal_apply hR MeasurableSet.of_discrete,
    hMap, annealedMendelSampleStepLaw_eq_uniform _ hg]
  have hCard : (Fintype.card I : ℝ) ≠ 0 := by positivity
  rw [show E = {z | ∀ j, z j = z (0 : Fin 2)} from rfl, uniformFun_real_constant]
  simp only [Fintype.card_fin, Fintype.card_prod, Nat.cast_mul, Nat.cast_ofNat]
  field_simp

theorem annealedMendelSampleStepLaw_real_same_pair
    (x : A → GeneSlot I) (hx : Function.Injective x) {a b : A} (hab : a ≠ b) :
    (annealedMendelSampleStepLaw x).real {z | z a = z b} =
      1 / (2 * (Fintype.card I : ℝ)) :=
  annealedMendelSampleStepLaw_real_same_pair_of_distinct x (fun h => hab (hx h))

theorem annealedMendelSampleStepLaw_real_triple
    (x : Fin 3 → GeneSlot I) (hx : Function.Injective x) :
    (annealedMendelSampleStepLaw x).real {z | ∀ j, z j = z 0} =
      (1 / (2 * (Fintype.card I : ℝ))) ^ 2 := by
  have hCard : (Fintype.card I : ℝ) ≠ 0 := by positivity
  rw [annealedMendelSampleStepLaw_eq_uniform x hx, uniformFun_real_constant]
  simp only [Fintype.card_fin, Fintype.card_prod, Nat.cast_mul, Nat.cast_ofNat]
  field_simp

theorem annealedMendelSampleStepLaw_real_only_pair_of_three
    (x : Fin 3 → GeneSlot I) (hx : Function.Injective x) {a b : Fin 3} (hab : a ≠ b) :
    (annealedMendelSampleStepLaw x).real {z | z a = z b ∧ ¬ ∀ j, z j = z 0} =
      1 / (2 * (Fintype.card I : ℝ)) - (1 / (2 * (Fintype.card I : ℝ))) ^ 2 := by
  let C : Set (Fin 3 → GeneSlot I) := {z | z a = z b}
  let T : Set (Fin 3 → GeneSlot I) := {z | ∀ j, z j = z 0}
  have hsub : T ⊆ C := fun z hz => (hz a).trans (hz b).symm
  have : IsProbabilityMeasure (annealedMendelSampleStepLaw x) := by
    rw [annealedMendelSampleStepLaw_eq_uniform x hx]
    infer_instance
  change (annealedMendelSampleStepLaw x).real (C \ T) = _
  rw [measureReal_sdiff hsub MeasurableSet.of_discrete]
  exact congrArg₂ Sub.sub (annealedMendelSampleStepLaw_real_same_pair x hx hab)
    (annealedMendelSampleStepLaw_real_triple x hx)

theorem annealedMendelSampleStepLaw_three_scaled_binary
    (x : Fin 3 → GeneSlot I) (hx : Function.Injective x) {a b : Fin 3} (hab : a ≠ b) :
    (Fintype.card I : ℝ) *
      (annealedMendelSampleStepLaw x).real {z | z a = z b ∧ ¬ ∀ j, z j = z 0} =
      1 / 2 - 1 / (4 * (Fintype.card I : ℝ)) := by
  rw [annealedMendelSampleStepLaw_real_only_pair_of_three x hx hab]
  have : (Fintype.card I : ℝ) ≠ 0 := by positivity
  field_simp
  ring

theorem annealedMendelSampleStepLaw_three_scaled_triple
    (x : Fin 3 → GeneSlot I) (hx : Function.Injective x) :
    (Fintype.card I : ℝ) * (annealedMendelSampleStepLaw x).real {z | ∀ j, z j = z 0} =
      1 / (4 * (Fintype.card I : ℝ)) := by
  rw [annealedMendelSampleStepLaw_real_triple x hx]
  have : (Fintype.card I : ℝ) ≠ 0 := by positivity
  field_simp
  ring

end Rhone.Coalescent.PedigreeConditioning
