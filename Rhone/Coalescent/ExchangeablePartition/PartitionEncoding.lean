/-
Released under Apache 2.0 license as described in the file LICENSE.
Source: sauers2026_descent, LICENSE.
-/
/-
Provenance:
  source: https://github.com/SauersML/Descent
  commit: 28bbf4915b40b80e84ec9354e0bf450b0e4c7120
  path: Descent/Coalescent/Encoding.lean, Descent/Coalescent/Kernel.lean
  license: Apache-2.0
  authors: Sauers
  bib: sauers2026_descent
  declarations: Rhone.Coalescent.ExchangeablePartition.instFiniteER <-
    Descent.Coalescent.instFiniteER, Rhone.Coalescent.ExchangeablePartition.instMeasurableSpaceER
    <- Descent.Coalescent.instMeasurableSpaceER, Rhone.Coalescent.ExchangeablePartition.encode <-
    Descent.Coalescent.encode, Rhone.Coalescent.ExchangeablePartition.encode_injective <-
    Descent.Coalescent.encode_injective, Rhone.Coalescent.ExchangeablePartition.measurable_rel <-
    Descent.Coalescent.measurable_rel, Rhone.Coalescent.ExchangeablePartition.measurable_not_rel
    <- Descent.Coalescent.measurable_not_rel,
    Rhone.Coalescent.ExchangeablePartition.measurable_restrictInf <-
    Descent.Coalescent.measurable_restrictInf,
    Rhone.Coalescent.ExchangeablePartition.restrictInf_eq_of_encode_eq <-
    Descent.Coalescent.restrictInf_eq_of_encode_eq,
    Rhone.Coalescent.ExchangeablePartition.measurableSpace_EInf <-
    Descent.Coalescent.measurableSpace_EInf
  changes: Selected measurable-space declarations; renamed namespace; ported from Lean v4.24.0;
    omitted unused finite-type instance and process kernels; citing docstrings.
-/
module

public import Rhone.Coalescent.ExchangeablePartition.InfinitePartitions
public import Mathlib.MeasureTheory.MeasurableSpace.Constructions

/-! # Encoding equivalence relations as measurable binary coordinates -/

@[expose] public section

namespace Rhone.Coalescent.ExchangeablePartition

open MeasureTheory

/-- Source: sauers2026_descent, “Descent/Coalescent/Kernel.lean: instFiniteER”. -/
instance instFiniteER (n : ℕ) : Finite (Setoid (Fin n)) := by
  classical
  refine Finite.of_injective
    (fun ξ : Setoid (Fin n) ↦ fun y ↦ Finset.univ.filter (fun z ↦ ξ.r z y)) ?_
  intro ξ η h
  refine Setoid.ext fun x y ↦ ?_
  have hxy : Finset.univ.filter (fun z ↦ ξ.r z y) = Finset.univ.filter (fun z ↦ η.r z y) :=
    congrFun h y
  constructor
  · intro hr
    have hmem : x ∈ Finset.univ.filter (fun z ↦ ξ.r z y) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ x, hr⟩
    rw [hxy] at hmem
    exact (Finset.mem_filter.mp hmem).2
  · intro hr
    have hmem : x ∈ Finset.univ.filter (fun z ↦ η.r z y) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ x, hr⟩
    rw [← hxy] at hmem
    exact (Finset.mem_filter.mp hmem).2

/-- Source: sauers2026_descent, “Descent/Coalescent/Kernel.lean: instMeasurableSpaceER”. -/
scoped instance instMeasurableSpaceER (n : ℕ) : MeasurableSpace (Setoid (Fin n)) := ⊤

open Classical in
/-- Source: sauers2026_descent, “Descent/Coalescent/Encoding.lean: encode”. -/
noncomputable def encode (R : EInf) : ℕ × ℕ → Bool := fun p ↦ decide (R.r p.1 p.2)

/-- Source: sauers2026_descent, “Descent/Coalescent/Encoding.lean: encode_injective”. -/
theorem encode_injective : Function.Injective encode := by
  classical
  intro R S h
  refine Setoid.ext fun i j ↦ ?_
  have hij : decide (R.r i j) = decide (S.r i j) := congrFun h (i, j)
  by_cases hR : R.r i j
  · have hS : S.r i j := by
      by_contra hS
      rw [decide_eq_true hR, decide_eq_false hS] at hij
      exact Bool.noConfusion hij
    exact ⟨fun _ ↦ hS, fun _ ↦ hR⟩
  · have hS : ¬ S.r i j := by
      intro hS
      rw [decide_eq_false hR, decide_eq_true hS] at hij
      exact Bool.noConfusion hij
    exact ⟨fun h' ↦ absurd h' hR, fun h' ↦ absurd h' hS⟩

/-- Source: sauers2026_descent, “Descent/Coalescent/Encoding.lean: measurableSpace_EInf”. -/
noncomputable scoped instance measurableSpace_EInf : MeasurableSpace EInf :=
  MeasurableSpace.comap encode inferInstance

/-- Source: sauers2026_descent, “Descent/Coalescent/Encoding.lean: measurable_rel”. -/
theorem measurable_rel (i j : ℕ) : MeasurableSet {R : EInf | R.r i j} := by
  refine ⟨(fun f : ℕ × ℕ → Bool ↦ f (i, j)) ⁻¹' {true}, ?_, ?_⟩
  · exact (measurable_pi_apply (i, j)) (measurableSet_singleton true)
  · ext R
    simp [encode]

/-- Source: sauers2026_descent, “Descent/Coalescent/Encoding.lean: measurable_not_rel”. -/
theorem measurable_not_rel (i j : ℕ) : MeasurableSet {R : EInf | ¬ R.r i j} := by
  have h := (measurable_rel i j).compl
  have hset : {R : EInf | R.r i j}ᶜ = {R : EInf | ¬ R.r i j} := rfl
  rwa [hset] at h

/-- Source: sauers2026_descent, “Descent/Coalescent/Encoding.lean: measurable_restrictInf”. -/
theorem measurable_restrictInf (n : ℕ) : Measurable (restrictInf n) := by
  classical
  refine measurable_to_countable' fun ξ ↦ ?_
  have hpre : (restrictInf n) ⁻¹' {ξ}
      = ⋂ (p : Fin n × Fin n),
          (if ξ.r p.1 p.2 then {R : EInf | R.r (p.1 : ℕ) (p.2 : ℕ)}
            else {R : EInf | ¬ R.r (p.1 : ℕ) (p.2 : ℕ)}) := by
    ext R
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iInter]
    constructor
    · intro hR p
      subst hR
      by_cases hp : (restrictInf n R).r p.1 p.2
      · rw [ite_eq_left hp]
        exact hp
      · rw [ite_eq_right hp]
        exact hp
    · intro hR
      refine Setoid.ext fun x y ↦ ?_
      have hxy := hR (x, y)
      by_cases hp : ξ.r x y
      · rw [ite_eq_left hp] at hxy
        exact ⟨fun _ ↦ hp, fun _ ↦ hxy⟩
      · rw [ite_eq_right hp] at hxy
        exact ⟨fun h ↦ absurd h hxy, fun h ↦ absurd h hp⟩
  rw [hpre]
  refine MeasurableSet.iInter fun p ↦ ?_
  by_cases hp : ξ.r p.1 p.2
  · rw [ite_eq_left hp]
    exact measurable_rel _ _
  · rw [ite_eq_right hp]
    exact measurable_not_rel _ _

/-- Source: sauers2026_descent, “Encoding.lean: restrictInf_eq_of_encode_eq”. -/
theorem restrictInf_eq_of_encode_eq {R S : EInf} (h : encode R = encode S) (n : ℕ) :
    restrictInf n R = restrictInf n S := by
  rw [encode_injective h]

end Rhone.Coalescent.ExchangeablePartition
