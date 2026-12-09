/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.TwoLocus.ZeroMutationFixation

/-! # Stationary pure-gamete mixtures with zero mutation at both loci -/

@[expose] public section

namespace Rhone.Coalescent

open MeasureTheory MvPolynomial Diffusion Set Filter Finset
open scoped NNReal

variable {KA KB : ℕ} {ρ : ℝ} {πA : Fin KA → ℝ} {πB : Fin KB → ℝ}
variable {i₀ : Fin KA} {σ : ℝ} {π : Measure (gameteSimplex KA KB)}

def twoLocusPureGamete (g : Fin KA × Fin KB) : gameteSimplex KA KB := by
  refine ⟨fun h => if h = g then 1 else 0, ⟨?_, ?_⟩⟩
  · intro h
    change 0 ≤ (if h = g then (1 : ℝ) else 0)
    split_ifs <;> norm_num
  · change (∑ h : Fin KA × Fin KB, if h = g then (1 : ℝ) else 0) = 1
    simp

@[simp] theorem twoLocusPureGamete_apply (g h : Fin KA × Fin KB) :
    (twoLocusPureGamete g).val h = if h = g then 1 else 0 := rfl

theorem twoLocusPureGamete_injective :
    Function.Injective (twoLocusPureGamete (KA := KA) (KB := KB)) :=
  fun g h he => by
    by_contra hn
    have hv := congrArg (fun x : gameteSimplex KA KB => x.val g) he
    simp [hn] at hv

theorem eq_twoLocusPureGamete_of_fixed_faces {x : gameteSimplex KA KB}
    {a : Fin KA} {b : Fin KB} (ha : x ∈ twoLocusFixedAFace a) (hb : x ∈ twoLocusFixedBFace b) :
    x = twoLocusPureGamete (a, b) := by
  have hz (g : Fin KA × Fin KB) (hg : g ≠ (a, b)) : x.val g = 0 := by
    obtain ⟨i, j⟩ := g
    by_cases hi : i = a
    · subst i
      exact hb j (fun hj => hg (Prod.ext rfl hj)) a
    · exact ha i hi j
  have h₁ : x.val (a, b) = 1 := by
    have hsum := x.property.2
    rw [sum_eq_single (a, b) (fun g _ hg => hz g hg)
      (fun hn => (hn (mem_univ _)).elim)] at hsum
    exact hsum
  apply Subtype.ext
  funext g
  by_cases hg : g = (a, b)
  · subst g
    simp [h₁]
  · simp [hg, hz g hg]

theorem stationaryLaw_pureGamete_ae_of_zero_mutation
    (hπ : IsStationaryLaw 0 0 ρ πA πB i₀ σ π)
    (hπA : ∑ i, πA i = 1) (hπB : ∑ j, πB j = 1) :
    ∀ᵐ x ∂π, ∃ g : Fin KA × Fin KB, x = twoLocusPureGamete g := by
  filter_upwards [stationaryLaw_fixedAFace_ae_of_zero_mutation hπ hπB,
    stationaryLaw_fixedBFace_ae_of_zero_mutation hπ hπA] with x hxA hxB
  obtain ⟨a, ha⟩ := hxA
  obtain ⟨b, hb⟩ := hxB
  exact ⟨(a, b), eq_twoLocusPureGamete_of_fixed_faces ha hb⟩

theorem stationaryLaw_eq_sum_pureGamete_dirac_of_zero_mutation
    (hπ : IsStationaryLaw 0 0 ρ πA πB i₀ σ π)
    (hπA : ∑ i, πA i = 1) (hπB : ∑ j, πB j = 1) :
    π = ∑ g, π {twoLocusPureGamete g} • Measure.dirac (twoLocusPureGamete g) := by
  classical
  let S : Finset (gameteSimplex KA KB) := univ.image twoLocusPureGamete
  have hS : ∀ᵐ x ∂π, x ∈ S := by
    filter_upwards [stationaryLaw_pureGamete_ae_of_zero_mutation hπ hπA hπB] with x hx
    obtain ⟨g, rfl⟩ := hx
    exact mem_image_of_mem _ (mem_univ g)
  have h := Measure.ae_mem_finset_iff.1 hS
  dsimp only [S] at h
  rwa [sum_image (fun _ _ _ _ e => twoLocusPureGamete_injective e)] at h

theorem eval_twoLocusGenerator_pureGamete_of_zero_mutation
    (g : Fin KA × Fin KB) (f : MvPolynomial (Fin KA × Fin KB) ℝ) :
    eval (twoLocusPureGamete g).val (twoLocusGenerator 0 0 ρ πA πB i₀ σ f) = 0 := by
  classical
  have hA (i : Fin KA) : eval (twoLocusPureGamete g).val (margA (KB := KB) i) =
      if i = g.1 then 1 else 0 := by
    obtain ⟨a, b⟩ := g
    by_cases hi : i = a <;> simp [margA, Prod.ext_iff, hi]
  have hB (j : Fin KB) : eval (twoLocusPureGamete g).val (margB (KA := KA) j) =
      if j = g.2 then 1 else 0 := by
    obtain ⟨a, b⟩ := g
    by_cases hj : j = b <;> simp [margB, Prod.ext_iff, hj]
  have hd (h : Fin KA × Fin KB) :
      eval (twoLocusPureGamete g).val (twoLocusDrift 0 0 ρ πA πB i₀ σ h) = 0 := by
    obtain ⟨i, j⟩ := h
    by_cases hi : i = g.1 <;> by_cases hj : j = g.2
    · subst i j
      simp [twoLocusDrift, neutralDrift, hA, hB, eq_comm]
    · simp [twoLocusDrift, neutralDrift, hA, hB, Prod.ext_iff, hi, hj]
    · simp [twoLocusDrift, neutralDrift, hA, hB, Prod.ext_iff, hi, hj]
    · simp [twoLocusDrift, neutralDrift, hA, hB, Prod.ext_iff, hi, hj]
  rw [eval_twoLocusGenerator_eq_sum]
  simp only [hd, zero_mul, sum_const_zero, zero_add]
  simp only [twoLocusPureGamete_apply, ite_mul, one_mul, zero_mul]
  simp

theorem exists_isProcessStationary_of_pureGametes
    [IsProbabilityMeasure π]
    (hπ : ∀ᵐ x ∂π, ∃ g : Fin KA × Fin KB, x = twoLocusPureGamete g) :
    ∃ Q : Measure C(ℝ≥0, Fin KA × Fin KB → ℝ), IsProcessStationary 0 0 ρ πA πB i₀ σ π Q := by
  let ψ (x : gameteSimplex KA KB) : C(ℝ≥0, Fin KA × Fin KB → ℝ) :=
    ContinuousMap.const _ x.val
  let Q := π.map ψ
  have hψ : Measurable ψ :=
    (ContinuousMap.continuous_of_continuous_uncurry ψ
      (continuous_subtype_val.comp continuous_fst)).measurable
  have hQ : IsProbabilityMeasure Q :=
    (Measure.isProbabilityMeasure_map_iff hψ.aemeasurable).2 inferInstance
  have hMarg (t : ℝ≥0) : Q.map (fun w => w t) = π.map Subtype.val := by
    rw [Measure.map_map (ContinuousMap.measurable_eval t) hψ]
    rfl
  let Γ : Set C(ℝ≥0, Fin KA × Fin KB → ℝ) := range (fun g => ψ (twoLocusPureGamete g))
  have hΓ : MeasurableSet Γ := (Set.finite_range _).measurableSet
  have hQΓ : ∀ᵐ w ∂Q, w ∈ Γ := (ae_map_iff hψ.aemeasurable hΓ).2 (hπ.mono fun x hx => by
    obtain ⟨g, rfl⟩ := hx
    exact mem_range_self g)
  have hmem : ∀ᵐ w ∂Q, ∀ t, w t ∈ gameteSimplex KA KB := by
    filter_upwards [hQΓ] with w hw t
    obtain ⟨g, rfl⟩ := hw
    exact (twoLocusPureGamete g).property
  refine ⟨Q, ⟨hQ, hMarg 0, hmem, ?_⟩, hMarg⟩
  intro f s t _ k r _ h
  apply integral_eq_zero_of_ae
  filter_upwards [hQΓ] with w hw
  obtain ⟨g, rfl⟩ := hw
  simp [ψ, eval_twoLocusGenerator_pureGamete_of_zero_mutation]

theorem exists_isProcessStationary_zero_mutation_iff
    (hπA : ∑ i, πA i = 1) (hπB : ∑ j, πB j = 1) :
    (∃ Q : Measure C(ℝ≥0, Fin KA × Fin KB → ℝ), IsProcessStationary 0 0 ρ πA πB i₀ σ π Q) ↔
    IsProbabilityMeasure π ∧ (∀ᵐ x ∂π, ∃ g : Fin KA × Fin KB, x = twoLocusPureGamete g) := by
  constructor
  · rintro ⟨Q, hQ⟩
    exact ⟨hQ.isStationaryLaw.1,
      stationaryLaw_pureGamete_ae_of_zero_mutation hQ.isStationaryLaw hπA hπB⟩
  · rintro ⟨hprob, hpure⟩
    let : IsProbabilityMeasure π := hprob
    exact exists_isProcessStationary_of_pureGametes hpure

theorem isProcessStationary_dirac_pureGamete_of_zero_mutation (g : Fin KA × Fin KB) :
    ∃ Q : Measure C(ℝ≥0, Fin KA × Fin KB → ℝ),
      IsProcessStationary 0 0 ρ πA πB i₀ σ (Measure.dirac (twoLocusPureGamete g)) Q := by
  apply exists_isProcessStationary_of_pureGametes
  simp only [ae_dirac_eq, eventually_pure]
  exact ⟨g, rfl⟩

end Rhone.Coalescent
