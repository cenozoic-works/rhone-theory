/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Real

/-! # Finite kernels read from independent table rows -/

@[expose] public section

namespace Rhone.MarkovChain

open Finset Function MeasureTheory

variable {n : ℕ} {R : Fin (n + 1) → Type*} [∀ i, MeasurableSpace (R i)]
  [∀ i, Countable (R i)] [∀ i, DiscreteMeasurableSpace (R i)]
  {S : Type*} [Fintype S] {A : Type*}

theorem measureReal_prod_state_step {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [DiscreteMeasurableSpace X] [DiscreteMeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (f : X → S) (g : S → Y → A) (y : A) :
    (μ.prod ν).real {d | g (f d.1) d.2 = y} =
      ∑ s : S, μ.real {d | f d = s} * ν.real {d | g s d = y} := by
  let U (s : S) : Set (X × Y) := {d | f d = s} ×ˢ {d | g s d = y}
  have he : {d : X × Y | g (f d.1) d.2 = y} = ⋃ s : S, U s := by
    ext d
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, U, Set.mem_prod]
    exact ⟨fun h => ⟨f d.1, rfl, h⟩, by rintro ⟨s, h₁, h₂⟩; rwa [h₁]⟩
  have hd : Pairwise (Disjoint on U) := by
    intro s t hst
    exact Set.disjoint_left.2 fun d hs ht => hst (hs.1.symm.trans ht.1)
  have hm (s : S) : MeasurableSet (U s) :=
    MeasurableSet.of_discrete.prod MeasurableSet.of_discrete
  rw [he, measureReal_iUnion_fintype hd hm]
  exact sum_congr rfl fun _ _ => measureReal_prod_prod _ _

theorem measureReal_pi_fresh_row
    (κ : ∀ i, Measure (R i)) [∀ i, IsProbabilityMeasure (κ i)] (i : Fin (n + 1))
    (f : (∀ t, R t) → S) (g : S → R i → A) (y : A)
    (hignore : ∀ a b, (∀ t, t ≠ i → a t = b t) → f a = f b) :
    (Measure.pi κ).real {d | g (f d) (d i) = y} =
      ∑ s : S, (Measure.pi κ).real {d | f d = s} * (κ i).real {d | g s d = y} := by
  classical
  let E := MeasurableEquiv.piFinSuccAbove R i
  let τ := Measure.pi (fun j => κ (i.succAbove j))
  obtain ⟨a₀⟩ : Nonempty (R i) := nonempty_of_isProbabilityMeasure (κ i)
  let f' (d : ∀ j, R (i.succAbove j)) := f (E.symm (a₀, d))
  have heval (a : R i) (d : ∀ j, R (i.succAbove j)) : E.symm (a, d) i = a := by simp [E]
  have hf (a : R i) (d : ∀ j, R (i.succAbove j)) : f (E.symm (a, d)) = f' d := by
    apply hignore
    intro t ht
    obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq ht
    simp [E]
  have hm := (measurePreserving_piFinSuccAbove κ i).symm E
  change MeasurePreserving E.symm ((κ i).prod τ) (Measure.pi κ) at hm
  have htotal (D : Set (∀ t, R t)) :
      (Measure.pi κ).real D = ((κ i).prod τ).real (E.symm ⁻¹' D) := by
    rw [← hm.map_eq, map_measureReal_apply E.symm.measurable MeasurableSet.of_discrete]
  have hprev (s : S) : (Measure.pi κ).real {d | f d = s} = τ.real {d | f' d = s} := by
    rw [htotal]
    have he : E.symm ⁻¹' {d | f d = s} = Set.univ ×ˢ {d | f' d = s} := by
      ext ⟨a, d⟩
      simp [hf]
    rw [he, measureReal_prod_prod, probReal_univ, one_mul]
  rw [htotal]
  have hpre : E.symm ⁻¹' {d | g (f d) (d i) = y} = {d | g (f' d.2) d.1 = y} := by
    ext ⟨a, d⟩
    exact Iff.of_eq (by simp only [Set.mem_preimage, Set.mem_ofPred_eq, heval, hf])
  rw [hpre]
  have hswap : ((κ i).prod τ).real {d | g (f' d.2) d.1 = y} =
      (τ.prod (κ i)).real {d | g (f' d.1) d.2 = y} := by
    rw [← Measure.prod_swap, map_measureReal_apply measurable_swap MeasurableSet.of_discrete]
    rfl
  rw [hswap, measureReal_prod_state_step τ (κ i) f' g y]
  simp_rw [hprev]

theorem sum_latent_state_step {X U : Type*} [MeasurableSpace X] [DiscreteMeasurableSpace X]
    [Fintype U] (μ : Measure X) [IsFiniteMeasure μ]
    (f : X → U) (observe : U → S) (Q : S → ℝ) :
    ∑ u : U, μ.real {d | f d = u} * Q (observe u) =
      ∑ s : S, μ.real {d | observe (f d) = s} * Q s := by
  classical
  rw [← Finset.sum_fiberwise univ observe]
  apply sum_congr rfl
  intro s _
  rw [show (∑ u ∈ univ.filter (fun u => observe u = s), μ.real {d | f d = u} * Q (observe u)) =
      ∑ u ∈ univ.filter (fun u => observe u = s), μ.real {d | f d = u} * Q s from
    sum_congr rfl (fun _ hu => by rw [(mem_filter.1 hu).2])]
  rw [← sum_mul]
  congr 1
  have he : {d | observe (f d) = s} =
      ⋃ u ∈ univ.filter (fun u => observe u = s), {d | f d = u} := by
    ext d
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, mem_filter, mem_univ, true_and]
    exact ⟨fun h => ⟨f d, h, rfl⟩, by rintro ⟨u, hu, h⟩; rwa [h]⟩
  rw [he, measureReal_biUnion_finset]
  · intro a _ c _ hac
    exact Set.disjoint_left.2 fun _ h₁ h₂ => hac (h₁.symm.trans h₂)
  · exact fun _ _ => MeasurableSet.of_discrete

end Rhone.MarkovChain
