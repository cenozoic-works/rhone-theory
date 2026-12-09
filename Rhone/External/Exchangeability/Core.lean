/-
Copyright (c) 2025 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
/-
Provenance:
  source: https://github.com/cameronfreer/exchangeability
  commit: e0532e59ceff23edab44dda9ab0655debbc9cc22
  path: Exchangeability/Core.lean
  license: Apache-2.0
  authors: Cameron Freer
  bib: freer2026_exchangeability_martingale
  declarations: _private.Rhone.Coalescent.External.Exchangeability.Core.0.Rhone.Coalescent.External.Exchangeability.prefixCylinder_mem_prefixCylinders <- _private.Exchangeability.Core.0.Exchangeability.prefixCylinder_mem_prefixCylinders, [https://github.com/cameronfreer/exchangeability/blob/e0532e59ceff23edab44dda9ab0655debbc9cc22/Exchangeability/Core.lean]
    _private.Rhone.Coalescent.External.Exchangeability.Core.0.Rhone.Coalescent.External.Exchangeability.takePrefix_measurable <- _private.Exchangeability.Core.0.Exchangeability.takePrefix_measurable, [https://github.com/cameronfreer/exchangeability/blob/e0532e59ceff23edab44dda9ab0655debbc9cc22/Exchangeability/Core.lean]
    _private.Rhone.Coalescent.External.Exchangeability.Core.0.Rhone.Coalescent.External.Exchangeability.cylinder_subset_prefixCylinders <- _private.Exchangeability.Core.0.Exchangeability.cylinder_subset_prefixCylinders, [https://github.com/cameronfreer/exchangeability/blob/e0532e59ceff23edab44dda9ab0655debbc9cc22/Exchangeability/Core.lean]
    _private.Rhone.Coalescent.External.Exchangeability.Core.0.Rhone.Coalescent.External.Exchangeability.extendSet_measurable <- _private.Exchangeability.Core.0.Exchangeability.extendSet_measurable, [https://github.com/cameronfreer/exchangeability/blob/e0532e59ceff23edab44dda9ab0655debbc9cc22/Exchangeability/Core.lean]
    _private.Rhone.Coalescent.External.Exchangeability.Core.0.Rhone.Coalescent.External.Exchangeability.pathLaw_map_prefix_perm <- _private.Exchangeability.Core.0.Exchangeability.pathLaw_map_prefix_perm, [https://github.com/cameronfreer/exchangeability/blob/e0532e59ceff23edab44dda9ab0655debbc9cc22/Exchangeability/Core.lean]
    Rhone.Coalescent.External.Exchangeability.measurable_reindex <- Exchangeability.measurable_reindex, [https://github.com/cameronfreer/exchangeability/blob/e0532e59ceff23edab44dda9ab0655debbc9cc22/Exchangeability/Core.lean]
    Rhone.Coalescent.External.Exchangeability.measure_eq_of_fin_marginals_eq <- Exchangeability.measure_eq_of_fin_marginals_eq, [https://github.com/cameronfreer/exchangeability/blob/e0532e59ceff23edab44dda9ab0655debbc9cc22/Exchangeability/Core.lean]
    _private.Rhone.Coalescent.External.Exchangeability.Core.0.Rhone.Coalescent.External.Exchangeability.lt_permBound_fin <- _private.Exchangeability.Core.0.Exchangeability.lt_permBound_fin, [https://github.com/cameronfreer/exchangeability/blob/e0532e59ceff23edab44dda9ab0655debbc9cc22/Exchangeability/Core.lean]
    Rhone.Coalescent.External.Exchangeability.prefixProj <- Exchangeability.prefixProj, [https://github.com/cameronfreer/exchangeability/blob/e0532e59ceff23edab44dda9ab0655debbc9cc22/Exchangeability/Core.lean]
    _private.Rhone.Coalescent.External.Exchangeability.Core.0.Rhone.Coalescent.External.Exchangeability.totalMass_eq_of_fin_marginals_eq <- _private.Exchangeability.Core.0.Exchangeability.totalMass_eq_of_fin_marginals_eq, [https://github.com/cameronfreer/exchangeability/blob/e0532e59ceff23edab44dda9ab0655debbc9cc22/Exchangeability/Core.lean]
    _private.Rhone.Coalescent.External.Exchangeability.Core.0.Rhone.Coalescent.External.Exchangeability.prefixCylinder <- _private.Exchangeability.Core.0.Exchangeability.prefixCylinder, [https://github.com/cameronfreer/exchangeability/blob/e0532e59ceff23edab44dda9ab0655debbc9cc22/Exchangeability/Core.lean]
    Rhone.Coalescent.External.Exchangeability.measure_eq_of_fin_marginals_eq_prob <- Exchangeability.measure_eq_of_fin_marginals_eq_prob, [https://github.com/cameronfreer/exchangeability/blob/e0532e59ceff23edab44dda9ab0655debbc9cc22/Exchangeability/Core.lean]
    _private.Rhone.Coalescent.External.Exchangeability.Core.0.Rhone.Coalescent.External.Exchangeability.marginals_perm_eq <- _private.Exchangeability.Core.0.Exchangeability.marginals_perm_eq, [https://github.com/cameronfreer/exchangeability/blob/e0532e59ceff23edab44dda9ab0655debbc9cc22/Exchangeability/Core.lean]
    _private.Rhone.Coalescent.External.Exchangeability.Core.0.Rhone.Coalescent.External.Exchangeability.le_permBound <- _private.Exchangeability.Core.0.Exchangeability.le_permBound, [https://github.com/cameronfreer/exchangeability/blob/e0532e59ceff23edab44dda9ab0655debbc9cc22/Exchangeability/Core.lean]
    Rhone.Coalescent.External.Exchangeability.reindex <- Exchangeability.reindex, [https://github.com/cameronfreer/exchangeability/blob/e0532e59ceff23edab44dda9ab0655debbc9cc22/Exchangeability/Core.lean]
    _private.Rhone.Coalescent.External.Exchangeability.Core.0.Rhone.Coalescent.External.Exchangeability.mem_prefixCylinder <- _private.Exchangeability.Core.0.Exchangeability.mem_prefixCylinder, [https://github.com/cameronfreer/exchangeability/blob/e0532e59ceff23edab44dda9ab0655debbc9cc22/Exchangeability/Core.lean]
    _private.Rhone.Coalescent.External.Exchangeability.Core.0.Rhone.Coalescent.External.Exchangeability.pathLaw_map_prefix <- _private.Exchangeability.Core.0.Exchangeability.pathLaw_map_prefix, [https://github.com/cameronfreer/exchangeability/blob/e0532e59ceff23edab44dda9ab0655debbc9cc22/Exchangeability/Core.lean]
    Rhone.Coalescent.External.Exchangeability.fullyExchangeable_iff_pathLaw_invariant <- Exchangeability.fullyExchangeable_iff_pathLaw_invariant, [https://github.com/cameronfreer/exchangeability/blob/e0532e59ceff23edab44dda9ab0655debbc9cc22/Exchangeability/Core.lean]
    Rhone.Coalescent.External.Exchangeability.prefixProj_apply <- Exchangeability.prefixProj_apply, [https://github.com/cameronfreer/exchangeability/blob/e0532e59ceff23edab44dda9ab0655debbc9cc22/Exchangeability/Core.lean]
    _private.Rhone.Coalescent.External.Exchangeability.Core.0.Rhone.Coalescent.External.Exchangeability.approxPerm_apply_cast <- _private.Exchangeability.Core.0.Exchangeability.approxPerm_apply_cast, [https://github.com/cameronfreer/exchangeability/blob/e0532e59ceff23edab44dda9ab0655debbc9cc22/Exchangeability/Core.lean]
    Rhone.Coalescent.External.Exchangeability.exchangeable_iff_fullyExchangeable <- Exchangeability.exchangeable_iff_fullyExchangeable, [https://github.com/cameronfreer/exchangeability/blob/e0532e59ceff23edab44dda9ab0655debbc9cc22/Exchangeability/Core.lean]
    _private.Rhone.Coalescent.External.Exchangeability.Core.0.Rhone.Coalescent.External.Exchangeability.exists_approxPerm <- _private.Exchangeability.Core.0.Exchangeability.exists_approxPerm, [https://github.com/cameronfreer/exchangeability/blob/e0532e59ceff23edab44dda9ab0655debbc9cc22/Exchangeability/Core.lean]
    _private.Rhone.Coalescent.External.Exchangeability.Core.0.Rhone.Coalescent.External.Exchangeability.permBound <- _private.Exchangeability.Core.0.Exchangeability.permBound, [https://github.com/cameronfreer/exchangeability/blob/e0532e59ceff23edab44dda9ab0655debbc9cc22/Exchangeability/Core.lean]
    _private.Rhone.Coalescent.External.Exchangeability.Core.0.Rhone.Coalescent.External.Exchangeability.approxPerm_apply_cast_coe <- _private.Exchangeability.Core.0.Exchangeability.approxPerm_apply_cast_coe, [https://github.com/cameronfreer/exchangeability/blob/e0532e59ceff23edab44dda9ab0655debbc9cc22/Exchangeability/Core.lean]
    _private.Rhone.Coalescent.External.Exchangeability.Core.0.Rhone.Coalescent.External.Exchangeability.pathLaw_map_reindex_comm <- _private.Exchangeability.Core.0.Exchangeability.pathLaw_map_reindex_comm, [https://github.com/cameronfreer/exchangeability/blob/e0532e59ceff23edab44dda9ab0655debbc9cc22/Exchangeability/Core.lean]
    Rhone.Coalescent.External.Exchangeability.pathLaw <- Exchangeability.pathLaw, [https://github.com/cameronfreer/exchangeability/blob/e0532e59ceff23edab44dda9ab0655debbc9cc22/Exchangeability/Core.lean]
    Rhone.Coalescent.External.Exchangeability.measurable_prefixProj <- Exchangeability.measurable_prefixProj, [https://github.com/cameronfreer/exchangeability/blob/e0532e59ceff23edab44dda9ab0655debbc9cc22/Exchangeability/Core.lean]
    _private.Rhone.Coalescent.External.Exchangeability.Core.0.Rhone.Coalescent.External.Exchangeability.isPiSystem_prefixCylinders <- _private.Exchangeability.Core.0.Exchangeability.isPiSystem_prefixCylinders, [https://github.com/cameronfreer/exchangeability/blob/e0532e59ceff23edab44dda9ab0655debbc9cc22/Exchangeability/Core.lean]
    _private.Rhone.Coalescent.External.Exchangeability.Core.0.Rhone.Coalescent.External.Exchangeability.takePrefix <- _private.Exchangeability.Core.0.Exchangeability.takePrefix, [https://github.com/cameronfreer/exchangeability/blob/e0532e59ceff23edab44dda9ab0655debbc9cc22/Exchangeability/Core.lean]
    _private.Rhone.Coalescent.External.Exchangeability.Core.0.Rhone.Coalescent.External.Exchangeability.takePrefix_prefixProj <- _private.Exchangeability.Core.0.Exchangeability.takePrefix_prefixProj, [https://github.com/cameronfreer/exchangeability/blob/e0532e59ceff23edab44dda9ab0655debbc9cc22/Exchangeability/Core.lean]
    _private.Rhone.Coalescent.External.Exchangeability.Core.0.Rhone.Coalescent.External.Exchangeability.prefixCylinder_inter <- _private.Exchangeability.Core.0.Exchangeability.prefixCylinder_inter, [https://github.com/cameronfreer/exchangeability/blob/e0532e59ceff23edab44dda9ab0655debbc9cc22/Exchangeability/Core.lean]
    _private.Rhone.Coalescent.External.Exchangeability.Core.0.Rhone.Coalescent.External.Exchangeability.approxPerm <- _private.Exchangeability.Core.0.Exchangeability.approxPerm, [https://github.com/cameronfreer/exchangeability/blob/e0532e59ceff23edab44dda9ab0655debbc9cc22/Exchangeability/Core.lean]
    _private.Rhone.Coalescent.External.Exchangeability.Core.0.Rhone.Coalescent.External.Exchangeability.extendSet <- _private.Exchangeability.Core.0.Exchangeability.extendSet, [https://github.com/cameronfreer/exchangeability/blob/e0532e59ceff23edab44dda9ab0655debbc9cc22/Exchangeability/Core.lean]
    _private.Rhone.Coalescent.External.Exchangeability.Core.0.Rhone.Coalescent.External.Exchangeability.prefixCylinders_eq_of_fin_marginals_eq <- _private.Exchangeability.Core.0.Exchangeability.prefixCylinders_eq_of_fin_marginals_eq, [https://github.com/cameronfreer/exchangeability/blob/e0532e59ceff23edab44dda9ab0655debbc9cc22/Exchangeability/Core.lean]
    _private.Rhone.Coalescent.External.Exchangeability.Core.0.Rhone.Coalescent.External.Exchangeability.measurable_of_mem_prefixCylinders <- _private.Exchangeability.Core.0.Exchangeability.measurable_of_mem_prefixCylinders, [https://github.com/cameronfreer/exchangeability/blob/e0532e59ceff23edab44dda9ab0655debbc9cc22/Exchangeability/Core.lean]
    _private.Rhone.Coalescent.External.Exchangeability.Core.0.Rhone.Coalescent.External.Exchangeability.generateFrom_prefixCylinders <- _private.Exchangeability.Core.0.Exchangeability.generateFrom_prefixCylinders, [https://github.com/cameronfreer/exchangeability/blob/e0532e59ceff23edab44dda9ab0655debbc9cc22/Exchangeability/Core.lean]
    Rhone.Coalescent.External.Exchangeability.reindex_apply <- Exchangeability.reindex_apply, [https://github.com/cameronfreer/exchangeability/blob/e0532e59ceff23edab44dda9ab0655debbc9cc22/Exchangeability/Core.lean]
    _private.Rhone.Coalescent.External.Exchangeability.Core.0.Rhone.Coalescent.External.Exchangeability.prefixCylinders <- _private.Exchangeability.Core.0.Exchangeability.prefixCylinders, [https://github.com/cameronfreer/exchangeability/blob/e0532e59ceff23edab44dda9ab0655debbc9cc22/Exchangeability/Core.lean]
    _private.Rhone.Coalescent.External.Exchangeability.Core.0.Rhone.Coalescent.External.Exchangeability.exchangeable_finite_marginals_eq_reindexed <- _private.Exchangeability.Core.0.Exchangeability.exchangeable_finite_marginals_eq_reindexed, [https://github.com/cameronfreer/exchangeability/blob/e0532e59ceff23edab44dda9ab0655debbc9cc22/Exchangeability/Core.lean]
    _private.Rhone.Coalescent.External.Exchangeability.Core.0.Rhone.Coalescent.External.Exchangeability.lt_permBound_of_lt <- _private.Exchangeability.Core.0.Exchangeability.lt_permBound_of_lt [https://github.com/cameronfreer/exchangeability/blob/e0532e59ceff23edab44dda9ab0655debbc9cc22/Exchangeability/Core.lean]
  changes: Ported from Lean v4.30.0 to v4.35.0-rc3; wrapped declarations in
    Rhone.Coalescent.External; updated Mathlib proof APIs without changing statements;
    converted to public modules; shortened comments.
Source: freer2026_exchangeability_martingale, “Exchangeability/Core.lean”.
-/
module
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Logic.Equiv.Fintype
public import Mathlib.MeasureTheory.Constructions.Cylinders
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
public import Mathlib.Tactic.Measurability
public import Rhone.External.Exchangeability.Contractability
/-! # Imported exchangeability: Core -/
@[expose] public section
namespace Rhone.Coalescent.External
noncomputable section
open scoped BigOperators
open Equiv _root_.MeasureTheory _root_.Set
namespace Exchangeability
variable {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
def prefixProj (α : Type*) (n : ℕ) (x : ℕ → α) : Fin n → α :=
  fun i => x i
omit [MeasurableSpace α] in
/-- Source: freer2026_exchangeability_martingale, “Exchangeability/Core.lean: prefixProj_apply”. -/
@[simp]
lemma prefixProj_apply {n : ℕ} (x : ℕ → α) (i : Fin n) :
    prefixProj (α := α) n x i = x i := rfl
/--
Source: freer2026_exchangeability_martingale, “Exchangeability/Core.lean: measurable_prefixProj”. -/
@[fun_prop]
lemma measurable_prefixProj {n : ℕ} :
    Measurable (prefixProj (α := α) n) := by
  unfold prefixProj; fun_prop
private def prefixCylinder {n : ℕ} (S : Set (Fin n → α)) : Set (ℕ → α) :=
  (prefixProj (α := α) n) ⁻¹' S
omit [MeasurableSpace α] in
/-- Source: freer2026_exchangeability_martingale, “Exchangeability/Core.lean: mem_prefixCylinder”.
-/
@[simp]
private lemma mem_prefixCylinder {n : ℕ} {S : Set (Fin n → α)} {x : ℕ → α} :
    x ∈ prefixCylinder (α := α) S ↔ prefixProj (α := α) n x ∈ S := Iff.rfl
private def prefixCylinders : Set (Set (ℕ → α)) :=
  {A | ∃ n, ∃ S : Set (Fin n → α), MeasurableSet S ∧ A = prefixCylinder (α := α) S}
/-- Source: freer2026_exchangeability_martingale, “Exchangeability/Core.lean:
prefixCylinder_mem_prefixCylinders”. -/
private lemma prefixCylinder_mem_prefixCylinders {n : ℕ} {S : Set (Fin n → α)}
    (hS : MeasurableSet S) :
    prefixCylinder (α := α) S ∈ prefixCylinders (α := α) :=
  ⟨n, S, hS, rfl⟩
/-- Source: freer2026_exchangeability_martingale, “Exchangeability/Core.lean:
measurable_of_mem_prefixCylinders”. -/
private lemma measurable_of_mem_prefixCylinders {A : Set (ℕ → α)}
    (hA : A ∈ prefixCylinders (α := α)) : MeasurableSet A := by
  classical
  rcases hA with ⟨n, S, hS, rfl⟩
  exact (measurable_prefixProj (α := α) (n := n)) hS
section Extend
variable {m n : ℕ}
private def takePrefix (hmn : m ≤ n) (x : Fin n → α) : Fin m → α :=
  fun i => x (Fin.castLE hmn i)
omit [MeasurableSpace α] in
/--
Source: freer2026_exchangeability_martingale, “Exchangeability/Core.lean: takePrefix_prefixProj”. -/
@[simp]
private lemma takePrefix_prefixProj {hmn : m ≤ n} (x : ℕ → α) :
    takePrefix (α := α) hmn (prefixProj (α := α) n x) = prefixProj (α := α) m x := by
  ext i; simp [takePrefix]
private def extendSet (hmn : m ≤ n) (S : Set (Fin m → α)) : Set (Fin n → α) :=
  {x | takePrefix (α := α) hmn x ∈ S}
omit [MeasurableSpace α] in
/-- Source: freer2026_exchangeability_martingale, “Exchangeability/Core.lean: prefixCylinder_inter”.
-/
private lemma prefixCylinder_inter {m n : ℕ} {S : Set (Fin m → α)} {T : Set (Fin n → α)} :
    prefixCylinder (α := α) S ∩ prefixCylinder (α := α) T =
      prefixCylinder (α := α)
        (extendSet (α := α) (Nat.le_max_left _ _) S ∩
          extendSet (α := α) (Nat.le_max_right _ _) T) := by
  ext x
  simp only [Set.mem_inter_iff, mem_prefixCylinder, extendSet, Set.mem_ofPred_eq,
      takePrefix_prefixProj]
end Extend
section Measurable
/--
Source: freer2026_exchangeability_martingale, “Exchangeability/Core.lean: takePrefix_measurable”. -/
@[fun_prop]
private lemma takePrefix_measurable {m n : ℕ} (hmn : m ≤ n) :
    Measurable (takePrefix (α := α) hmn) := by
  unfold takePrefix; fun_prop
/-- Source: freer2026_exchangeability_martingale, “Exchangeability/Core.lean: extendSet_measurable”.
-/
@[measurability]
private lemma extendSet_measurable {m n : ℕ} {S : Set (Fin m → α)} {hmn : m ≤ n}
    (hS : MeasurableSet S) : MeasurableSet (extendSet (α := α) hmn S) :=
  (takePrefix_measurable (α := α) hmn) hS
/-- Source: freer2026_exchangeability_martingale, “Exchangeability/Core.lean:
isPiSystem_prefixCylinders”. -/
private lemma isPiSystem_prefixCylinders :
    IsPiSystem (prefixCylinders (α := α)) := by
  classical
  rintro A ⟨m, S, hS, rfl⟩ B ⟨n, T, hT, rfl⟩ hAB
  use max m n
  use extendSet (α := α) (Nat.le_max_left m n) S ∩
      extendSet (α := α) (Nat.le_max_right m n) T
  constructor
  · exact MeasurableSet.inter
      (extendSet_measurable (α := α) (hmn := Nat.le_max_left m n) hS)
      (extendSet_measurable (α := α) (hmn := Nat.le_max_right m n) hT)
  · exact prefixCylinder_inter (α := α)
/-- Source: freer2026_exchangeability_martingale, “Exchangeability/Core.lean:
cylinder_subset_prefixCylinders”. -/
private lemma cylinder_subset_prefixCylinders {s : Finset ℕ} {S : Set (∀ _ : s, α)}
    (hS : MeasurableSet S) :
    MeasureTheory.cylinder (α := fun _ : ℕ => α) s S ∈ prefixCylinders (α := α) := by
  classical
  let N := s.sup id + 1
  have h_mem : ∀ i ∈ s, i < N := by
    intro i hi
    have hle : i ≤ s.sup id := by exact Finset.le_sup (f := id) hi
    omega
  let pull : (Fin N → α) → (∀ i : s, α) := fun x => fun y => x ⟨y.1, h_mem y.1 y.2⟩
  have hpull_meas : Measurable pull := by fun_prop
  exact prefixCylinder_mem_prefixCylinders (α := α) (hpull_meas hS)
/-- Source: freer2026_exchangeability_martingale, “Exchangeability/Core.lean:
generateFrom_prefixCylinders”. -/
private lemma generateFrom_prefixCylinders :
    MeasurableSpace.generateFrom (prefixCylinders (α := α)) =
      (inferInstance : MeasurableSpace (ℕ → α)) := by
  classical
  refine le_antisymm ?_ ?_
  · refine MeasurableSpace.generateFrom_le ?_
    rintro A hA
    exact measurable_of_mem_prefixCylinders (α := α) hA
  · have h_subset :
      MeasurableSpace.generateFrom
          (MeasureTheory.measurableCylinders fun _ : ℕ => α)
        ≤ MeasurableSpace.generateFrom (prefixCylinders (α := α)) := by
      refine MeasurableSpace.generateFrom_mono ?_
      intro A hA
      obtain ⟨s, S, hS, rfl⟩ :=
        (MeasureTheory.mem_measurableCylinders (α := fun _ : ℕ => α) A).1 hA
      exact cylinder_subset_prefixCylinders (α := α) hS
    simpa [MeasureTheory.generateFrom_measurableCylinders
      (α := fun _ : ℕ => α)] using h_subset
/-- Source: freer2026_exchangeability_martingale, “Exchangeability/Core.lean:
totalMass_eq_of_fin_marginals_eq”. -/
private lemma totalMass_eq_of_fin_marginals_eq {μ ν : Measure (ℕ → α)}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ n (S : Set (Fin n → α)) (_hS : MeasurableSet S),
        Measure.map (prefixProj (α := α) n) μ S =
        Measure.map (prefixProj (α := α) n) ν S) :
    μ Set.univ = ν Set.univ := by
  classical
  simpa [Measure.map_apply_of_aemeasurable
    ((measurable_prefixProj (α := α) (n := 1)).aemeasurable)]
    using h 1 Set.univ MeasurableSet.univ
/-- Source: freer2026_exchangeability_martingale, “Exchangeability/Core.lean:
prefixCylinders_eq_of_fin_marginals_eq”. -/
private lemma prefixCylinders_eq_of_fin_marginals_eq {μ ν : Measure (ℕ → α)}
    (h : ∀ n (S : Set (Fin n → α)) (_hS : MeasurableSet S),
        Measure.map (prefixProj (α := α) n) μ S =
        Measure.map (prefixProj (α := α) n) ν S)
    (A : Set (ℕ → α)) (hA : A ∈ prefixCylinders (α := α)) :
    μ A = ν A := by
  classical
  obtain ⟨n, S, hS, rfl⟩ := hA
  simp only [prefixCylinder, ← Measure.map_apply_of_aemeasurable
    ((measurable_prefixProj (α := α) (n := n)).aemeasurable) hS]
  exact h n S hS
/-- Source: freer2026_exchangeability_martingale, “Exchangeability/Core.lean:
measure_eq_of_fin_marginals_eq”. -/
theorem measure_eq_of_fin_marginals_eq {μ ν : Measure (ℕ → α)}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ n (S : Set (Fin n → α)) (_hS : MeasurableSet S),
        Measure.map (prefixProj (α := α) n) μ S =
        Measure.map (prefixProj (α := α) n) ν S) : μ = ν := by
  classical
  apply MeasureTheory.ext_of_generate_finite (C := prefixCylinders (α := α))
  · simp [generateFrom_prefixCylinders (α := α)]
  · exact isPiSystem_prefixCylinders (α := α)
  · exact prefixCylinders_eq_of_fin_marginals_eq (α := α) h
  · exact totalMass_eq_of_fin_marginals_eq (α := α) h
/-- Source: freer2026_exchangeability_martingale, “Exchangeability/Core.lean:
measure_eq_of_fin_marginals_eq_prob”. -/
theorem measure_eq_of_fin_marginals_eq_prob {μ ν : Measure (ℕ → α)}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : ∀ n (S : Set (Fin n → α)) (_hS : MeasurableSet S),
        Measure.map (prefixProj (α := α) n) μ S =
        Measure.map (prefixProj (α := α) n) ν S) : μ = ν := by
  classical
  exact measure_eq_of_fin_marginals_eq (α := α) (μ := μ) (ν := ν) h
end Measurable
section Probability
def reindex (π : Equiv.Perm ℕ) (x : ℕ → α) : ℕ → α := fun i => x (π i)
omit [MeasurableSpace α] in
/-- Source: freer2026_exchangeability_martingale, “Exchangeability/Core.lean: reindex_apply”. -/
@[simp]
lemma reindex_apply {π : Equiv.Perm ℕ} (x : ℕ → α) (i : ℕ) :
    reindex (α := α) π x i = x (π i) := rfl
/-- Source: freer2026_exchangeability_martingale, “Exchangeability/Core.lean: measurable_reindex”.
-/
@[fun_prop]
lemma measurable_reindex {π : Equiv.Perm ℕ} :
    Measurable (reindex (α := α) π) := by
  unfold reindex; fun_prop
def pathLaw (μ : Measure Ω) (X : ℕ → Ω → α) : Measure (ℕ → α) :=
  Measure.map (fun ω => fun i => X i ω) μ
/-- Source: freer2026_exchangeability_martingale, “Exchangeability/Core.lean: pathLaw_map_prefix”.
-/
private lemma pathLaw_map_prefix (μ : Measure Ω) (X : ℕ → Ω → α)
    (hX : ∀ i, Measurable (X i)) (n : ℕ) :
    Measure.map (prefixProj (α := α) n) (pathLaw (α := α) μ X) =
      Measure.map (fun ω => fun i : Fin n => X i ω) μ := by
  classical
  have hmeas : Measurable fun ω => fun i : ℕ => X i ω := by
    fun_prop
  refine Measure.map_map (μ := μ)
    (f := fun ω => fun i : ℕ => X i ω)
    (g := prefixProj (α := α) n)
    (measurable_prefixProj (α := α) (n := n))
    hmeas
/--
Source: freer2026_exchangeability_martingale, “Exchangeability/Core.lean: pathLaw_map_prefix_perm”.
-/
private lemma pathLaw_map_prefix_perm (μ : Measure Ω) (X : ℕ → Ω → α)
    (hX : ∀ i, Measurable (X i)) (π : Equiv.Perm ℕ) (n : ℕ) :
    Measure.map (prefixProj (α := α) n)
        (Measure.map (reindex (α := α) π) (pathLaw (α := α) μ X)) =
      Measure.map (fun ω => fun i : Fin n => X (π i) ω) μ := by
  classical
  have hreindex :
      Measurable fun x : ℕ → α => reindex (α := α) π x := measurable_reindex (α := α) (π := π)
  calc
    Measure.map (prefixProj (α := α) n)
        (Measure.map (reindex (α := α) π) (pathLaw (α := α) μ X))
      = Measure.map (prefixProj (α := α) n ∘ reindex (α := α) π) (pathLaw (α := α) μ X) := by
        rw [Measure.map_map (measurable_prefixProj (α := α) (n := n)) hreindex]
    _ = Measure.map (prefixProj (α := α) n ∘ reindex (α := α) π)
        (Measure.map (fun ω => fun i : ℕ => X i ω) μ) := by rw [pathLaw]
    _ = Measure.map ((prefixProj (α := α) n ∘ reindex (α := α) π) ∘ fun ω => fun i : ℕ => X i ω)
        μ := Measure.map_map ((measurable_prefixProj (α := α) (n := n)).comp hreindex) (by
        fun_prop)
    _ = Measure.map (fun ω => fun i : Fin n => X (π i) ω) μ := rfl
/-- Source: freer2026_exchangeability_martingale, “Exchangeability/Core.lean:
fullyExchangeable_iff_pathLaw_invariant”. -/
lemma fullyExchangeable_iff_pathLaw_invariant {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : ℕ → Ω → α}
    (hX : ∀ i, Measurable (X i)) :
    FullyExchangeable μ X ↔
      ∀ π, Measure.map (reindex (α := α) π) (pathLaw (α := α) μ X)
        = pathLaw (α := α) μ X := by
  classical
  simp only [pathLaw]
  constructor
  · intro hFull π
    rw [Measure.map_map (measurable_reindex (α := α) (π := π))
      (by fun_prop)]
    exact hFull π
  · intro hPath π
    have := hPath π
    rwa [Measure.map_map (measurable_reindex (α := α) (π := π))
      (by fun_prop)] at this
section Approximation
variable (π : Equiv.Perm ℕ) (n : ℕ)
private def permBound : ℕ :=
  max n ((Finset.range n).sup fun i : ℕ => π i + 1)
/-- Source: freer2026_exchangeability_martingale, “Exchangeability/Core.lean: le_permBound”. -/
private lemma le_permBound : n ≤ permBound π n := le_max_left _ _
/-- Source: freer2026_exchangeability_martingale, “Exchangeability/Core.lean: lt_permBound_of_lt”.
-/
private lemma lt_permBound_of_lt {i : ℕ} (hi : i < n) :
    π i < permBound π n := by
  classical
  have h_mem : i ∈ Finset.range n := by simp [hi]
  have hsup : π i + 1 ≤ (Finset.range n).sup fun j => π j + 1 := by
    apply Finset.le_sup (f := fun j => π j + 1) h_mem
  have : π i < (Finset.range n).sup fun j => π j + 1 :=
    lt_of_lt_of_le (Nat.lt_succ_self _) hsup
  exact lt_of_lt_of_le this (Nat.le_max_right _ _)
/-- Source: freer2026_exchangeability_martingale, “Exchangeability/Core.lean: lt_permBound_fin”. -/
private lemma lt_permBound_fin {i : Fin n} :
    π i < permBound π n := lt_permBound_of_lt (π := π) (n := n) i.isLt
/-- Source: freer2026_exchangeability_martingale, “Exchangeability/Core.lean: exists_approxPerm”. -/
private theorem exists_approxPerm :
    ∃ σ : Equiv.Perm (Fin (permBound π n)), ∀ i : Fin n,
      σ (Fin.castLE (le_permBound (π := π) (n := n)) i)
        = ⟨π i, lt_permBound_fin (π := π) (n := n) (i := i)⟩ :=
  Equiv.Perm.exists_extending_pair
    (f := Fin.castLE (le_permBound (π := π) (n := n)))
    (g := fun i => ⟨π i, lt_permBound_fin (π := π) (n := n) (i := i)⟩)
    (Fin.castLE_injective _)
    (fun _ _ hij => Fin.ext (π.injective (Fin.mk.inj hij)))
private def approxPerm : Equiv.Perm (Fin (permBound π n)) :=
  Classical.choose (exists_approxPerm (π := π) (n := n))
/--
Source: freer2026_exchangeability_martingale, “Exchangeability/Core.lean: approxPerm_apply_cast”. -/
private lemma approxPerm_apply_cast {i : Fin n} :
    approxPerm (π := π) (n := n)
        (Fin.castLE (le_permBound (π := π) (n := n)) i)
      = ⟨π i, lt_permBound_fin (π := π) (n := n) (i := i)⟩ :=
  Classical.choose_spec (exists_approxPerm (π := π) (n := n)) i
/-- Source: freer2026_exchangeability_martingale, “Exchangeability/Core.lean:
approxPerm_apply_cast_coe”. -/
@[simp]
private lemma approxPerm_apply_cast_coe {i : Fin n} :
    ((approxPerm (π := π) (n := n)
        (Fin.castLE (le_permBound (π := π) (n := n)) i)) : ℕ) = π i := by
  classical
  have := congrArg (fun x : Fin (permBound π n) => (x : ℕ))
    (approxPerm_apply_cast (π := π) (n := n) (i := i))
  simpa using this
end Approximation
/-- Source: freer2026_exchangeability_martingale, “Exchangeability/Core.lean: marginals_perm_eq”. -/
private lemma marginals_perm_eq {μ : Measure Ω} (X : ℕ → Ω → α)
    (hX : ∀ i, Measurable (X i)) (hμ : Exchangeable μ X)
    (π : Equiv.Perm ℕ) (n : ℕ) :
    Measure.map (fun ω => fun i : Fin n => X (π i) ω) μ =
      Measure.map (fun ω => fun i : Fin n => X i ω) μ := by
  classical
  by_cases hn : n = 0
  · subst hn
    congr
    funext ω
    ext i
    exact Fin.elim0 i
  · set m := permBound (π := π) n with hm_def
    have hm : n ≤ m := le_permBound (π := π) (n := n)
    set σ := approxPerm (π := π) (n := n) with hσ_def
    have hσ := hμ m σ
    have hX₁ : Measurable fun ω => fun i : Fin m => X i ω := by
      fun_prop
    have hX₂ : Measurable fun ω => fun i : Fin m => X (σ i) ω := by
      fun_prop
    have hproj : Measurable (takePrefix (α := α) hm) := takePrefix_measurable (α := α) hm
    have hmap₁ :=
      Measure.map_map (μ := μ)
        (f := fun ω => fun i : Fin m => X (σ i) ω)
        (g := takePrefix (α := α) hm) hproj hX₂
    have hmap₂ :=
      Measure.map_map (μ := μ)
        (f := fun ω => fun i : Fin m => X i ω)
        (g := takePrefix (α := α) hm) hproj hX₁
    have hσ' := congrArg (fun ν => Measure.map (takePrefix (α := α) hm) ν) hσ
    have hσ'' :
        Measure.map ((takePrefix (α := α) hm) ∘ fun ω => fun i : Fin m => X (σ i) ω) μ =
          Measure.map ((takePrefix (α := α) hm) ∘ fun ω => fun i : Fin m => X i ω) μ := by
      rw [← hmap₁, ← hmap₂]
      exact hσ'
    have hcomp₁ :
        ((takePrefix (α := α) hm) ∘ fun ω => fun i : Fin m => X (σ i) ω)
          = fun ω => fun i : Fin n => X (π i) ω := by
      funext ω i
      simp [Function.comp, takePrefix, hσ_def,
        approxPerm_apply_cast_coe (π := π) (n := n) (i := i)]
    have hcomp₂ :
        ((takePrefix (α := α) hm) ∘ fun ω => fun i : Fin m => X i ω)
          = fun ω => fun i : Fin n => X i ω := by
      funext ω i
      simp [Function.comp, takePrefix]
    simpa [Function.comp, hcomp₁, hcomp₂] using hσ''
/-- Source: freer2026_exchangeability_martingale, “Exchangeability/Core.lean:
exchangeable_finite_marginals_eq_reindexed”. -/
private lemma exchangeable_finite_marginals_eq_reindexed {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : ℕ → Ω → α}
    (hX : ∀ i, Measurable (X i)) (hEx : Exchangeable μ X)
    (μX : Measure (ℕ → α)) (hμX : μX = pathLaw μ X) (π : Equiv.Perm ℕ) :
    ∀ n (S : Set (Fin n → α)) (_hS : MeasurableSet S),
        Measure.map (prefixProj (α := α) n) μX S =
          Measure.map (prefixProj (α := α) n)
            (Measure.map (reindex (α := α) π) μX) S := by
  intro n S hS
  have h1 := pathLaw_map_prefix (α := α) μ X hX n
  have h2 := pathLaw_map_prefix_perm (α := α) μ X hX π n
  have hperm := marginals_perm_eq (μ := μ) (X := X) hX hEx π n
  have hlhs :
      Measure.map (prefixProj (α := α) n) μX =
        Measure.map (fun ω => fun i : Fin n => X i ω) μ := by
    rwa [hμX]
  have hrhs :
      Measure.map (prefixProj (α := α) n)
          (Measure.map (reindex (α := α) π) μX) =
        Measure.map (fun ω => fun i : Fin n => X (π i) ω) μ := by
    rwa [hμX]
  rw [hlhs, hrhs]
  exact (congrArg (fun ν => ν S) hperm).symm
/--
Source: freer2026_exchangeability_martingale, “Exchangeability/Core.lean: pathLaw_map_reindex_comm”.
-/
private lemma pathLaw_map_reindex_comm {μ : Measure Ω} {X : ℕ → Ω → α}
    (hX : ∀ i, Measurable (X i)) (μX : Measure (ℕ → α))
    (hμX : μX = pathLaw μ X) (π : Equiv.Perm ℕ) :
    Measure.map (fun ω => fun i : ℕ => X (π i) ω) μ =
      Measure.map (reindex (α := α) π) μX := by
  rw [hμX]
  simp only [pathLaw]
  rw [Measure.map_map (measurable_reindex (α := α) (π := π))
    (by fun_prop)]
  rfl
/-- Source: freer2026_exchangeability_martingale, “Exchangeability/Core.lean:
exchangeable_iff_fullyExchangeable”. -/
theorem exchangeable_iff_fullyExchangeable {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : ℕ → Ω → α}
    (hX : ∀ i, Measurable (X i)) :
    Exchangeable μ X ↔ FullyExchangeable μ X := by
  classical
  constructor
  · intro hEx π
    let μX := pathLaw (α := α) μ X
    have hμ_univ : μ Set.univ = 1 := measure_univ
    have hμX_univ : μX Set.univ = 1 := by
      have hX_meas : Measurable fun ω => fun i : ℕ => X i ω := by fun_prop
      dsimp [μX, pathLaw]
      rw [Measure.map_apply_of_aemeasurable (hX_meas.aemeasurable) MeasurableSet.univ]
      simp [hμ_univ]
    let : IsProbabilityMeasure μX := ⟨hμX_univ⟩
    have hμXπ_univ :
        Measure.map (reindex (α := α) π) μX Set.univ = 1 := by
      rw [Measure.map_apply_of_aemeasurable
        (by simpa using (measurable_reindex (α := α) (π := π)).aemeasurable)
        MeasurableSet.univ]
      simp [hμX_univ]
    let : IsProbabilityMeasure (Measure.map (reindex (α := α) π) μX) :=
      ⟨hμXπ_univ⟩
    have hMarg := exchangeable_finite_marginals_eq_reindexed hX hEx μX rfl π
    have hEq :=
      measure_eq_of_fin_marginals_eq_prob (α := α)
        (μ := μX) (ν := Measure.map (reindex (α := α) π) μX) hMarg
    have hmap₁ := pathLaw_map_reindex_comm hX μX rfl π
    have hmap₂ : Measure.map (fun ω => fun i : ℕ => X i ω) μ = μX := by
      simp [μX, pathLaw]
    simpa [hmap₁, hmap₂] using hEq.symm
  · intro hFull
    exact FullyExchangeable.exchangeable (μ := μ) (X := X) hX hFull
end Probability
end Exchangeability
end
end Rhone.Coalescent.External
