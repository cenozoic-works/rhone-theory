/-
Copyright (c) 2025 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
/-
Provenance:
  source: https://github.com/cameronfreer/exchangeability
  commit: e0532e59ceff23edab44dda9ab0655debbc9cc22
  path: Exchangeability/Probability/InfiniteProduct.lean
  license: Apache-2.0
  authors: Cameron Freer
  bib: freer2026_exchangeability_martingale
  declarations: Rhone.Coalescent.External.Exchangeability.Probability.iidProduct_isProjectiveLimit <- Exchangeability.Probability.iidProduct_isProjectiveLimit, [https://github.com/cameronfreer/exchangeability/blob/e0532e59ceff23edab44dda9ab0655debbc9cc22/Exchangeability/Probability/InfiniteProduct.lean]
    Rhone.Coalescent.External.Exchangeability.Probability.iidProduct.instIsProbabilityMeasureForallNat <- Exchangeability.Probability.iidProduct.instIsProbabilityMeasureForallNat, [https://github.com/cameronfreer/exchangeability/blob/e0532e59ceff23edab44dda9ab0655debbc9cc22/Exchangeability/Probability/InfiniteProduct.lean]
    Rhone.Coalescent.External.Exchangeability.Probability.iidProduct <- Exchangeability.Probability.iidProduct, [https://github.com/cameronfreer/exchangeability/blob/e0532e59ceff23edab44dda9ab0655debbc9cc22/Exchangeability/Probability/InfiniteProduct.lean]
    Rhone.Coalescent.External.Exchangeability.Probability.iidProjectiveFamily <- Exchangeability.Probability.iidProjectiveFamily, [https://github.com/cameronfreer/exchangeability/blob/e0532e59ceff23edab44dda9ab0655debbc9cc22/Exchangeability/Probability/InfiniteProduct.lean]
    Rhone.Coalescent.External.Exchangeability.Probability.iidProduct.perm_eq <- Exchangeability.Probability.iidProduct.perm_eq [https://github.com/cameronfreer/exchangeability/blob/e0532e59ceff23edab44dda9ab0655debbc9cc22/Exchangeability/Probability/InfiniteProduct.lean]
  changes: Ported from Lean v4.30.0 to v4.35.0-rc3; wrapped declarations in
    Rhone.Coalescent.External; updated Mathlib proof APIs without changing statements;
    converted to public modules; shortened comments.
Source: freer2026_exchangeability_martingale, “Exchangeability/Probability/InfiniteProduct.lean”.
-/
module
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Constructions.ProjectiveFamilyContent
public import Mathlib.Probability.Kernel.IonescuTulcea.Traj
public import Mathlib.Topology.Basic
public import Mathlib.MeasureTheory.Constructions.Cylinders
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
public import Mathlib.Probability.ProductMeasure
/-! # Imported exchangeability: Probability / InfiniteProduct -/
@[expose] public section
namespace Rhone.Coalescent.External
noncomputable section
open scoped ENNReal _root_.MeasureTheory
open _root_.MeasureTheory _root_.Set _root_.ProbabilityTheory
namespace Exchangeability
namespace Probability
variable {α : Type*} [MeasurableSpace α]
def iidProjectiveFamily {ν : Measure α} [IsProbabilityMeasure ν] :
    ∀ I : Finset ℕ, Measure (∀ _ : I, α) :=
  fun I => Measure.pi (fun (_ : I) => ν)
def iidProduct (ν : Measure α) [IsProbabilityMeasure ν] : Measure (ℕ → α) :=
  Measure.infinitePi (fun _ : ℕ => ν)
/-- Source: freer2026_exchangeability_martingale, “Exchangeability/Probability/InfiniteProduct.lean:
iidProduct_isProjectiveLimit”. -/
lemma iidProduct_isProjectiveLimit {ν : Measure α} [IsProbabilityMeasure ν] :
    @IsProjectiveLimit ℕ (fun _ => α) (fun _ => inferInstance) (iidProduct ν)
        (iidProjectiveFamily (ν := ν)) :=
  fun I => by simp only [iidProduct, iidProjectiveFamily, Measure.infinitePi_map_restrict]
namespace iidProduct
variable (ν : Measure α) [IsProbabilityMeasure ν]
/-- Source: freer2026_exchangeability_martingale, “Exchangeability/Probability/InfiniteProduct.lean:
instIsProbabilityMeasureForallNat”. -/
instance : IsProbabilityMeasure (iidProduct ν) := by
  have : ∀ I : Finset ℕ, IsProbabilityMeasure (iidProjectiveFamily (ν := ν) I) := fun I => by
    change IsProbabilityMeasure (Measure.pi (fun (_ : I) => ν))
    infer_instance
  exact @IsProjectiveLimit.isProbabilityMeasure ℕ (fun _ => α) (fun _ => inferInstance)
    (iidProjectiveFamily (ν := ν)) (iidProduct ν) this (iidProduct_isProjectiveLimit (ν := ν))
/-- Source: freer2026_exchangeability_martingale, “Exchangeability/Probability/InfiniteProduct.lean:
perm_eq”. -/
lemma perm_eq {σ : Equiv.Perm ℕ} :
    (iidProduct ν).map (fun f => f ∘ σ) = iidProduct ν := by
  unfold iidProduct
  apply Measure.eq_infinitePi
  intro s t ht
  rw [Measure.map_apply _ (.pi s.countable_toSet (fun _ _ => ht _))]
  swap
  · fun_prop
  have h_preimage : (fun f : ℕ → α => f ∘ σ) ⁻¹' (Set.pi s t) =
      Set.pi (Finset.map σ.toEmbedding s) (fun j => t (σ.symm j)) := by
    ext f
    simp only [Set.mem_preimage, Set.mem_pi, Function.comp_apply,
               Finset.mem_coe, Finset.mem_map, Equiv.toEmbedding_apply]
    constructor
    · intro h j
      rintro ⟨i, hi, rfl⟩
      rw [σ.symm_apply_apply]
      exact h i hi
    · intro h i hi
      specialize h (σ i) ⟨i, hi, rfl⟩
      rwa [σ.symm_apply_apply] at h
  rw [h_preimage, Measure.infinitePi_pi]
  · rw [Finset.prod_map]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Equiv.toEmbedding_apply, σ.symm_apply_apply]
  · intro j hj
    simp only [Finset.mem_map, Equiv.toEmbedding_apply] at hj
    obtain ⟨i, hi, rfl⟩ := hj
    rw [show t (σ.symm (σ i)) = t i by rw [σ.symm_apply_apply]]
    exact ht i
end iidProduct
end Probability
end Exchangeability
end
end Rhone.Coalescent.External
