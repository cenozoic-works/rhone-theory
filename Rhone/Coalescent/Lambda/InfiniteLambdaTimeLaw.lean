/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.RestrictionFiniteDimLaw
public import Mathlib.Order.Fin.Tuple
public import Rhone.Coalescent.ExchangeablePartition.FiniteProjectiveFamily

/-! # Projective time laws for finite Lambda coalescents -/

@[expose] public section

namespace Rhone.Coalescent

open MeasureTheory MarkovChain Finset
open scoped NNReal ENNReal

variable {S : Type*} [Fintype S] [DecidableEq S]
  [MeasurableSpace S] [DiscreteMeasurableSpace S]

theorem finiteChain_fdd_map_removeNth (R : RateChain S) (x : S) {k : ℕ}
    (t : Fin (k + 1) → ℝ) (ht : Monotone t) (h0 : ∀ i, 0 ≤ t i) (j : Fin (k + 1)) :
    (R.fdd x t).map (Fin.removeNth j) = R.fdd x (Fin.removeNth j t) := by
  classical
  have hm : Measurable (Fin.removeNth j : (Fin (k + 1) → S) → Fin k → S) :=
    measurable_pi_iff.2 fun i => measurable_pi_apply _
  apply Measure.ext_of_singleton
  intro y
  rw [Measure.map_apply hm (measurableSet_singleton y)]
  have he : (Fin.removeNth j : (Fin (k + 1) → S) → Fin k → S) ⁻¹' {y} =
      ↑(Finset.univ.image (fun z : S => j.insertNth (α := fun _ => S) z y) :
        Finset (Fin (k + 1) → S)) := by
    ext z
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Finset.mem_coe, Finset.mem_image,
      Finset.mem_univ, true_and]
    constructor
    · intro hz
      exact ⟨z j, by simp [← hz, Fin.insertNth_removeNth]⟩
    · rintro ⟨a, rfl⟩
      simp
  rw [he, ← sum_measure_singleton]
  have hi : Function.Injective (fun z : S => j.insertNth (α := fun _ => S) z y) := by
    intro a b h
    simpa using congrFun h j
  rw [Finset.sum_image (fun a _ b _ h => hi h)]
  simp_rw [RateChain.fdd_apply_singleton]
  rw [← ENNReal.ofReal_sum_of_nonneg
    (fun z _ => R.fddMass_nonneg x ht h0 (j.insertNth z y)), R.sum_fddMass_insertNth]

theorem finiteChain_fdd_map_strictMono (R : RateChain S) (x : S) {m n : ℕ}
    (f : Fin m → Fin n) (hf : StrictMono f) (t : Fin n → ℝ)
    (ht : Monotone t) (h0 : ∀ i, 0 ≤ t i) :
    (R.fdd x t).map (fun y i => y (f i)) = R.fdd x (fun i => t (f i)) := by
  classical
  have hmn : m ≤ n := by simpa using Fintype.card_le_of_injective f hf.injective
  induction n generalizing m with
  | zero =>
    have hm : m = 0 := by omega
    subst m
    have he : f = id := hf.eq_id
    simp [he]
  | succ n ih =>
    by_cases heq : m = n + 1
    · subst m
      have he : f = id := hf.eq_id
      simp [he]
    · have hj : ∃ j : Fin (n + 1), ∀ i, f i ≠ j := by
        by_contra h
        push Not at h
        have hsurj : Function.Surjective f := fun j => h j
        have hc := Fintype.card_le_of_surjective f hsurj
        simp only [Fintype.card_fin] at hc
        omega
      obtain ⟨j, hj⟩ := hj
      have hchoose (i : Fin m) : ∃ z : Fin n, j.succAbove z = f i :=
        Fin.exists_succAbove_eq (hj i)
      let g : Fin m → Fin n := fun i => Classical.choose (hchoose i)
      have hg (i : Fin m) : j.succAbove (g i) = f i := Classical.choose_spec (hchoose i)
      have hgm : StrictMono g := by
        intro a b hab
        apply (Fin.strictMono_succAbove j).lt_iff_lt.mp
        rw [hg, hg]
        exact hf hab
      have hm : Measurable (Fin.removeNth j : (Fin (n + 1) → S) → Fin n → S) :=
        measurable_pi_iff.2 fun i => measurable_pi_apply _
      have hmg : Measurable (fun y : Fin n → S => fun i => y (g i)) :=
        measurable_pi_iff.2 fun i => measurable_pi_apply _
      have he : (fun y : Fin (n + 1) → S => fun i => y (f i)) =
          (fun y : Fin n → S => fun i => y (g i)) ∘ Fin.removeNth j := by
        funext y i
        change y (f i) = y (j.succAbove (g i))
        rw [hg]
      rw [he, ← Measure.map_map hmg hm, finiteChain_fdd_map_removeNth R x t ht h0 j,
        ih g hgm (Fin.removeNth j t) (ht.comp (Fin.strictMono_succAbove j).monotone)
          (fun i => h0 _) (by omega)]
      congr 1
      funext i
      change t (j.succAbove (g i)) = t (f i)
      rw [hg]

theorem finiteChain_fddFinset_projective (R : RateChain S) (x : S) :
    IsProjectiveMeasureFamily (α := fun _ : ℝ≥0 => S) (R.fddFinset x) := by
  classical
  intro I J hJI
  let eI := I.orderIsoOfFin rfl
  let eJ := J.orderIsoOfFin rfl
  let f : Fin J.card → Fin I.card := fun i => eI.symm ⟨(eJ i).val, hJI (eJ i).property⟩
  have hf : StrictMono f := by
    intro a b hab
    exact eI.symm.strictMono (show (eJ a).val < (eJ b).val from eJ.strictMono hab)
  let tI : Fin I.card → ℝ := fun i => ((eI i).val : ℝ)
  have hmono : Monotone tI := NNReal.coe_mono.comp ((Subtype.mono_coe _).comp eI.monotone)
  have h0 : ∀ i, 0 ≤ tI i := fun i => (eI i).val.coe_nonneg
  have hsel := finiteChain_fdd_map_strictMono R x f hf tI hmono h0
  have h := congrArg (fun μ : Measure (Fin J.card → S) =>
      μ.map (fun (y : Fin J.card → S) (j : J) => y (eJ.symm j))) hsel
  have hmI : Measurable (fun y : Fin I.card → S => fun i : Fin J.card => y (f i)) :=
    measurable_pi_iff.2 fun i => measurable_pi_apply _
  have hmJ : Measurable (fun y : Fin J.card → S => fun j : J => y (eJ.symm j)) :=
    measurable_pi_iff.2 fun j => measurable_pi_apply _
  rw [Measure.map_map hmJ hmI] at h
  have ht : (fun i => tI (f i)) = fun i => (((eJ i).val : ℝ≥0) : ℝ) := by
    funext i
    simp [tI, f]
  rw [ht] at h
  change (R.fdd x (fun i => ((eJ i).val : ℝ))).map
    (fun (y : Fin J.card → S) (j : J) => y (eJ.symm j)) = _
  rw [← h]
  unfold RateChain.fddFinset
  have hr : Measurable (Finset.restrict₂ (π := fun _ : ℝ≥0 => S) hJI) :=
    Finset.measurable_restrict₂ hJI
  have hmi : Measurable (fun (y : Fin I.card → S) (j : I) =>
      y ((I.orderIsoOfFin rfl).symm j)) :=
    measurable_pi_iff.2 fun j => measurable_pi_apply _
  rw [Measure.map_map hr hmi]
  congr 1
  funext y j
  change y (eI.symm ⟨(eJ (eJ.symm j)).val, _⟩) = y (eI.symm ⟨j.val, _⟩)
  simp only [eJ.apply_symm_apply]

theorem finiteChain_fddFinset_probability (R : RateChain S) (x : S) (I : Finset ℝ≥0) :
    IsProbabilityMeasure (R.fddFinset x I) := by
  classical
  let t : Fin I.card → ℝ := fun i => (((I.orderIsoOfFin rfl i : I).val : ℝ≥0) : ℝ)
  let : IsProbabilityMeasure (R.fdd x t) := R.isProbabilityMeasure_fdd x
    (NNReal.coe_mono.comp ((Subtype.mono_coe _).comp (I.orderIsoOfFin rfl).monotone))
    (fun i => (I.orderIsoOfFin rfl i : I).val.coe_nonneg)
  refine ⟨?_⟩
  rw [RateChain.fddFinset, Measure.map_apply
    (measurable_pi_iff.2 fun j => measurable_pi_apply _) MeasurableSet.univ]
  exact measure_univ

theorem finiteChain_pathLaw_existsUnique (R : RateChain S) (x : S) :
    ∃! μ : Measure (ℝ≥0 → S),
      IsProbabilityMeasure μ ∧ IsProjectiveLimit μ (R.fddFinset x) := by
  let : ∀ I, IsProbabilityMeasure (R.fddFinset x I) :=
    finiteChain_fddFinset_probability R x
  exact finite_projectiveLimit_existsUnique (X := fun _ : ℝ≥0 => S) (R.fddFinset x)
    (finiteChain_fddFinset_projective R x)

noncomputable def finiteChainPathLaw (R : RateChain S) (x : S) : Measure (ℝ≥0 → S) :=
  Classical.choose (finiteChain_pathLaw_existsUnique R x).exists

theorem finiteChainPathLaw_probability (R : RateChain S) (x : S) :
    IsProbabilityMeasure (finiteChainPathLaw R x) :=
  (Classical.choose_spec (finiteChain_pathLaw_existsUnique R x).exists).1

theorem finiteChainPathLaw_projective (R : RateChain S) (x : S) :
    IsProjectiveLimit (finiteChainPathLaw R x) (R.fddFinset x) :=
  (Classical.choose_spec (finiteChain_pathLaw_existsUnique R x).exists).2

theorem finiteChainPathLaw_unique (R : RateChain S) (x : S) (μ : Measure (ℝ≥0 → S))
    (hμ : IsProjectiveLimit μ (R.fddFinset x)) : μ = finiteChainPathLaw R x := by
  let : ∀ I, IsProbabilityMeasure (R.fddFinset x I) :=
    finiteChain_fddFinset_probability R x
  exact hμ.unique (finiteChainPathLaw_projective R x)

variable {T : Type*} [Fintype T] [DecidableEq T]
  [MeasurableSpace T] [DiscreteMeasurableSpace T]

theorem finiteChain_fddFinset_map_lumps {R : RateChain S} {R' : RateChain T}
    {f : S → T} (hf : R.Lumps f R') (x : S) (I : Finset ℝ≥0) :
    (R.fddFinset x I).map (fun y i => f (y i)) = R'.fddFinset (f x) I := by
  classical
  let e := I.orderIsoOfFin rfl
  let t : Fin I.card → ℝ := fun i => ((e i).val : ℝ)
  have ht : Monotone t := NNReal.coe_mono.comp ((Subtype.mono_coe _).comp e.monotone)
  have h0 : ∀ i, 0 ≤ t i := fun i => (e i).val.coe_nonneg
  have h := congrArg (fun μ : Measure (Fin I.card → T) =>
    μ.map (fun (y : Fin I.card → T) (i : I) => y (e.symm i))) (hf.map_fdd x ht h0)
  have hm : Measurable (fun (y : Fin I.card → T) (i : I) => y (e.symm i)) :=
    measurable_pi_iff.2 fun i => measurable_pi_apply _
  have hmf : Measurable (fun (y : Fin I.card → S) (i : Fin I.card) => f (y i)) :=
    measurable_pi_iff.2 fun i => (Measurable.of_discrete (f := f)).comp (measurable_pi_apply i)
  rw [Measure.map_map hm hmf] at h
  unfold RateChain.fddFinset
  have hre : Measurable (fun (y : Fin I.card → S) (i : I) => y (e.symm i)) :=
    measurable_pi_iff.2 fun i => measurable_pi_apply _
  have hfo : Measurable (fun (y : I → S) (i : I) => f (y i)) :=
    measurable_pi_iff.2 fun i => (Measurable.of_discrete (f := f)).comp (measurable_pi_apply i)
  rw [Measure.map_map hfo hre]
  exact h

end Rhone.Coalescent
