/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.TwoTypeAncestry.PhysicalSampleRestriction
public import Mathlib.Logic.Equiv.Fintype

/-! # A restriction of a uniform sample without replacement is uniform -/

@[expose] public section

namespace Rhone.MarkovChain.TwoTypeAugmented

open Finset MeasureTheory ProbabilityTheory Function
open scoped ENNReal

variable {N : ℕ} {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

private theorem uniformInjectiveSample_singleton (hα : Fintype.card α ≤ N) (f : α → Fin N) :
    (uniformInjectiveSample hα).real {f} =
      if Injective f then
        ((univ.filter (fun g : α → Fin N => Injective g)).card : ℝ)⁻¹ else 0 := by
  classical
  unfold uniformInjectiveSample
  rw [measureReal_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    PMF.uniformOfFinset_apply]
  simp only [mem_filter, mem_univ, true_and]
  split_ifs <;> simp

private theorem uniformInjectiveSample_map_perm (hα : Fintype.card α ≤ N)
    (p : Equiv.Perm (Fin N)) :
    (uniformInjectiveSample hα).map (fun f : α → Fin N => p ∘ f) = uniformInjectiveSample hα := by
  classical
  apply Measure.ext_of_singleton
  intro g
  have hmeas : Measurable (fun f : α → Fin N => p ∘ f) := measurable_of_countable _
  rw [Measure.map_apply hmeas (measurableSet_singleton _)]
  have he : (fun f : α → Fin N => p ∘ f) ⁻¹' {g} = {p.symm ∘ g} := by
    ext f
    change p ∘ f = g ↔ f = p.symm ∘ g
    constructor
    · intro h
      funext a
      exact (p.symm_apply_eq.2 ((congrFun h a).symm)).symm
    · rintro rfl
      funext a
      exact p.apply_symm_apply _
  rw [he]
  have hx : Injective (p.symm ∘ g) ↔ Injective g :=
    ⟨fun hi a b hab => hi (congrArg p.symm hab), fun hi => p.symm.injective.comp hi⟩
  have hh : (uniformInjectiveSample hα).real {p.symm ∘ g} =
      (uniformInjectiveSample hα).real {g} := by
    simp only [uniformInjectiveSample_singleton, hx]
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1 hh

omit [Fintype α] [DecidableEq α] in
private theorem exists_perm_comp_of_injective {f g : α → Fin N} (hf : Injective f)
    (hg : Injective g) : ∃ p : Equiv.Perm (Fin N), p ∘ f = g := by
  classical
  let e := (Equiv.ofInjective f hf).symm.trans (Equiv.ofInjective g hg)
  refine ⟨e.extendSubtype, ?_⟩
  funext a
  change e.extendSubtype (f a) = g a
  rw [Equiv.extendSubtype_apply_of_mem e _ (Set.mem_range_self a)]
  change ((Equiv.ofInjective g hg ((Equiv.ofInjective f hf).symm
    (Equiv.ofInjective f hf a))).val) = g a
  rw [Equiv.symm_apply_apply]
  rfl

theorem uniformInjectiveSample_map_restrict (e : α ↪ β)
    (hα : Fintype.card α ≤ N) (hβ : Fintype.card β ≤ N) :
    (uniformInjectiveSample hβ).map (fun g : β → Fin N => g ∘ e) =
      uniformInjectiveSample hα := by
  classical
  let U := uniformInjectiveSample hβ
  let V := uniformInjectiveSample hα
  let F (g : β → Fin N) : α → Fin N := g ∘ e
  let W := U.map F
  have hm : Measurable F := measurable_of_countable _
  have hw : IsProbabilityMeasure W := by
    unfold W
    exact (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
  let S := univ.filter (fun f : α → Fin N => Injective f)
  have hS : (↑S : Set (α → Fin N)) = {f | Injective f} := by ext f; simp [S]
  have hV : V (↑S : Set (α → Fin N)) = 1 := by
    rw [hS]
    exact uniformInjectiveSample_injective hα
  have hW : W (↑S : Set (α → Fin N)) = 1 := by
    rw [show W = U.map F from rfl, Measure.map_apply hm MeasurableSet.of_discrete, hS]
    apply le_antisymm
    · exact prob_le_one
    · rw [← uniformInjectiveSample_injective hβ]
      exact measure_mono fun g hg => hg.comp e.injective
  have hconst (f g : α → Fin N) (hf : Injective f) (hg : Injective g) :
      W.real {f} = W.real {g} := by
    obtain ⟨p, hp⟩ := exists_perm_comp_of_injective hf hg
    let H (f : α → Fin N) := p ∘ f
    let K (g : β → Fin N) := p ∘ g
    have hH : Measurable H := measurable_of_countable _
    have hK : Measurable K := measurable_of_countable _
    have hmap : W.map H = W := by
      change (U.map F).map H = U.map F
      rw [Measure.map_map hH hm, show H ∘ F = F ∘ K from rfl, ← Measure.map_map hm hK]
      exact congrArg (fun ν => ν.map F) (uniformInjectiveSample_map_perm hβ p)
    have he : H ⁻¹' {g} = {f} := by
      ext z
      change p ∘ z = g ↔ z = f
      rw [← hp]
      exact ⟨fun h => funext fun a => p.injective (congrFun h a), fun h => congrArg H h⟩
    calc
      W.real {f} = (W.map H).real {g} := by
        rw [map_measureReal_apply hH (measurableSet_singleton g), he]
      _ = _ := by rw [hmap]
  have hVreal : V.real (↑S : Set (α → Fin N)) = 1 := by
    rw [measureReal_def, hV, ENNReal.toReal_one]
  have hWreal : W.real (↑S : Set (α → Fin N)) = 1 := by
    rw [measureReal_def, hW, ENNReal.toReal_one]
  change W = V
  apply Measure.ext_of_singleton
  intro f
  have hreal : W.real {f} = V.real {f} := by
    by_cases hf : Injective f
    · have hfs : f ∈ S := by simp [S, hf]
      have hcard : (S.card : ℝ) ≠ 0 := by exact_mod_cast (card_pos.2 ⟨f, hfs⟩).ne'
      apply mul_left_cancel₀ hcard
      calc
        _ = ∑ g ∈ S, W.real {g} := by
          rw [show (∑ g ∈ S, W.real {g}) = ∑ _ ∈ S, W.real {f} from
            sum_congr rfl (fun g hg => hconst g f (mem_filter.1 hg).2 hf), sum_const, nsmul_eq_mul]
        _ = 1 := by rw [sum_measureReal_singleton, hWreal]
        _ = ∑ g ∈ S, V.real {g} := by rw [sum_measureReal_singleton, hVreal]
        _ = _ := by
          rw [show (∑ g ∈ S, V.real {g}) = ∑ _ ∈ S, V.real {f} from sum_congr rfl (fun g hg => by
            simp [V, uniformInjectiveSample_singleton, hf, (mem_filter.1 hg).2]), sum_const,
            nsmul_eq_mul]
    · have hs : ({f} : Set (α → Fin N)) ⊆ (↑S : Set (α → Fin N))ᶜ := by
        rw [hS]
        exact Set.singleton_subset_iff.2 hf
      have hWc : W ((↑S : Set (α → Fin N))ᶜ) = 0 := by
        rw [prob_compl_eq_one_sub MeasurableSet.of_discrete, hW, tsub_self]
      rw [measureReal_def, measure_mono_null hs hWc]
      simp [V, uniformInjectiveSample_singleton, hf]
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1 hreal

theorem stationaryPhysicalInitialLaw_map_restrict (e : α ↪ β)
    (hα : Fintype.card α ≤ N) (hβ : Fintype.card β ≤ N)
    (π : Fin (N + 1) → ℝ) (hπ₀ : ∀ j, 0 ≤ π j) (hπsum : ∑ j, π j = 1) :
    (stationaryPhysicalInitialLaw hβ π hπ₀ hπsum).map (restrictPhysicalState e) =
      stationaryPhysicalInitialLaw hα π hπ₀ hπsum := by
  unfold stationaryPhysicalInitialLaw
  change ((twoTypeStationaryRosterLaw π hπ₀ hπsum).prod (uniformInjectiveSample hβ)).map
      (Prod.map id (fun g : β → Fin N => g ∘ e)) = _
  rw [← Measure.map_prod_map _ _ measurable_id (measurable_of_countable _),
    Measure.map_id, uniformInjectiveSample_map_restrict e hα hβ]

end Rhone.MarkovChain.TwoTypeAugmented
