/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.Pedigree.Sample
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd

/-! # The conditional Mendelian sample path kernel -/

@[expose] public section

namespace Rhone.Coalescent.PedigreeConditioning

open MeasureTheory ProbabilityTheory

variable {I A B : Type*} [Fintype I] [DecidableEq I] [MeasurableSpace I] [DiscreteMeasurableSpace I]

noncomputable def mendelSampleKernel [Finite A] (start : ℕ) (x : A → GeneSlot I) :
    Kernel (ℕ → PedigreeLayer I) (ℕ → A → GeneSlot I) :=
  (Kernel.id ×ₖ Kernel.const _ (mendelMaskLaw I)).map
    (fun p => mendelSampleTrace p.1 start x p.2)

noncomputable instance [Finite A] (start : ℕ) (x : A → GeneSlot I) :
    IsMarkovKernel (mendelSampleKernel start x) := by
  exact Kernel.IsMarkovKernel.map _ (measurable_mendelSampleTrace_pedigree_mask start x)

theorem mendelSampleKernel_apply [Finite A] (start : ℕ) (x : A → GeneSlot I)
    (G : ℕ → PedigreeLayer I) :
    mendelSampleKernel start x G = mendelSamplePathLaw G start x := by
  rw [mendelSampleKernel, Kernel.map_apply _ (measurable_mendelSampleTrace_pedigree_mask start x),
    Kernel.prod_apply, Kernel.id_apply, Kernel.const_apply, Measure.dirac_prod,
    Measure.map_map (measurable_mendelSampleTrace_pedigree_mask start x) measurable_prodMk_left]
  rfl

theorem map_mendelSampleKernel_restrict [Finite A] [Finite B] (start : ℕ)
    (x : B → GeneSlot I) (g : A → B) :
    (mendelSampleKernel start x).map (fun w t => w t ∘ g) =
      mendelSampleKernel start (x ∘ g) := by
  have hProj : Measurable (fun w : ℕ → B → GeneSlot I => fun (t : ℕ) (a : A) => w t (g a)) :=
    Measurable.of_eval fun t =>
      Measurable.of_eval fun a => (measurable_pi_apply (g a)).comp (measurable_pi_apply t)
  ext1 G
  change (mendelSampleKernel start x).map (fun w t a => w t (g a)) G = _
  rw [Kernel.map_apply _ hProj, mendelSampleKernel_apply, mendelSampleKernel_apply]
  exact map_mendelSamplePathLaw_restrict G start x g

theorem compProd_mendelSampleKernel_eq_map [Finite A]
    (μ : Measure (ℕ → PedigreeLayer I)) [SFinite μ] (start : ℕ) (x : A → GeneSlot I) :
    μ ⊗ₘ mendelSampleKernel start x = (μ.prod (mendelMaskLaw I)).map
      (fun p => (p.1, mendelSampleTrace p.1 start x p.2)) := by
  have hJoint : Measurable (fun p : (ℕ → PedigreeLayer I) × (ℕ → SegregationMask I) =>
      (p.1, mendelSampleTrace p.1 start x p.2)) :=
    measurable_fst.prodMk (measurable_mendelSampleTrace_pedigree_mask start x)
  ext s hs
  rw [Measure.compProd_apply hs, Measure.map_apply hJoint hs, Measure.prod_apply (hJoint hs)]
  apply lintegral_congr
  intro G
  rw [mendelSampleKernel_apply, mendelSamplePathLaw,
    Measure.map_apply (measurable_mendelSampleTrace G start x) (measurable_prodMk_left hs)]
  rfl

end Rhone.Coalescent.PedigreeConditioning
