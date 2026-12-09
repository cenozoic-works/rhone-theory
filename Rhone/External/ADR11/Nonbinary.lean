/-
Provenance:
  source: https://github.com/vltanh/lean4-adr11
  commit: 2db7f81359758bc49f52bc13c51f2640f8f2a7fd
  path: ADR11/Nonbinary.lean
  license: Apache-2.0
  authors: The-Anh Vu-Le
  bib: vu_le2026_adr11
  declarations: Rhone.ADR11.section5_limit <- ADR11.section5_limit,
    Rhone.ADR11.lim_exists_resolution <- ADR11.lim_exists_resolution,
    Rhone.ADR11.lim_continuous_length <- ADR11.lim_continuous_length,
    Rhone.ADR11.lim_rootedDist_eq <- ADR11.lim_rootedDist_eq, Rhone.ADR11.lim_unrootedDist_eq <-
    ADR11.lim_unrootedDist_eq, Rhone.ADR11.lim_threeTaxa_unresolved <-
    ADR11.lim_threeTaxa_unresolved, Rhone.ADR11.section5_threeTaxa <- ADR11.section5_threeTaxa,
    Rhone.ADR11.lim_fourTaxa_quartets <- ADR11.lim_fourTaxa_quartets,
    Rhone.ADR11.port_nonbinary_lim_four_eq_zero <- ADR11.lim_four_eq_zero,
    Rhone.ADR11.section5_fourTaxa <- ADR11.section5_fourTaxa
  changes: namespace renamed to Rhone.ADR11; module imports relocated; seven Unicode helper names
    made ASCII; citing docstrings added; tactics restyled;
    private theorem helpers exposed with source-module prefixes
-/
module

public import Rhone.External.ADR11.MSC.Contract
public import Rhone.External.ADR11.Introduction
public import Rhone.External.ADR11.FourTaxa

/-! # ADR11 source port -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

@[expose] public section

namespace Rhone.ADR11

open Finset Real

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- Source: vu_le2026_adr11, “ADR11/Nonbinary.lean:43 ADR11.section5_limit”. -/
theorem section5_limit (σ : SpeciesTree X) {H : Finset (Finset X)} (hH : IsHierarchy H)
    (hsub : σ.clusters ⊆ H) (T : Finset (Finset X)) :
    Filter.Tendsto
      (fun ε : ℝ => unrootedDistOf H (fun A => if A ∈ σ.clusters then σ.length A else ε) id T)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (σ.unrootedDist id T)) :=
  (σ.tendsto_unrootedDistOf hH hsub id T).mono_left nhdsWithin_le_nhds

/-- Source: vu_le2026_adr11, “ADR11/Nonbinary.lean:53 ADR11.lim_exists_resolution”. -/
theorem lim_exists_resolution (σ : SpeciesTree X) {H : Finset (Finset X)} (hH : IsHierarchy H)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ τ : SpeciesTree X, τ.clusters = H ∧
      τ.length = fun A => if A ∈ σ.clusters then σ.length A else ε :=
  ⟨{ clusters := H
     univ_mem := hH.1
     singleton_mem := hH.2.1
     nonempty_of_mem := hH.2.2.1
     laminar := hH.2.2.2
     length := fun A => if A ∈ σ.clusters then σ.length A else ε
     length_pos := fun A _ hA => by
       split_ifs with h
       exacts [σ.length_pos A h hA, hε] }, rfl, rfl⟩

/-- Source: vu_le2026_adr11, “ADR11/Nonbinary.lean:68 ADR11.lim_continuous_length”. -/
theorem lim_continuous_length (σ : SpeciesTree X) (A : Finset X) :
    Continuous fun ε : ℝ => if A ∈ σ.clusters then σ.length A else ε :=
  continuous_if_const _ (fun _ => continuous_const) fun _ => continuous_id

/-- Source: vu_le2026_adr11, “ADR11/Nonbinary.lean:79 ADR11.lim_rootedDist_eq”. -/
theorem lim_rootedDist_eq (σ : SpeciesTree X) {H : Finset (Finset X)} (hH : IsHierarchy H)
    (hsub : σ.clusters ⊆ H) (G : Finset (Finset X)) (φ : (Finset X → ℝ) → ℝ)
    (hφ : ∀ τ : SpeciesTree X, τ.clusters = H → τ.rootedDist id G = φ τ.length)
    (hcont : ContinuousAt (fun ε : ℝ => φ fun A => if A ∈ σ.clusters then σ.length A else ε) 0) :
    σ.rootedDist id G = φ fun A => if A ∈ σ.clusters then σ.length A else 0 := by
  refine tendsto_nhds_unique_of_eventuallyEq
    ((lim_tendsto_rootedDist σ hH hsub id G).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0)))
    (hcont.tendsto.mono_left nhdsWithin_le_nhds)
    (eventually_nhdsWithin_of_forall fun ε (hε : 0 < ε) => ?_)
  obtain ⟨τ, hτ, hlen⟩ := lim_exists_resolution σ hH hε
  dsimp only
  rw [← hlen, ← hφ τ hτ, ← hτ]
  rfl

/-- Source: vu_le2026_adr11, “ADR11/Nonbinary.lean:96 ADR11.lim_unrootedDist_eq”. -/
theorem lim_unrootedDist_eq (σ : SpeciesTree X) {H : Finset (Finset X)} (hH : IsHierarchy H)
    (hsub : σ.clusters ⊆ H) (T : Finset (Finset X)) (φ : (Finset X → ℝ) → ℝ)
    (hφ : ∀ τ : SpeciesTree X, τ.clusters = H → τ.unrootedDist id T = φ τ.length)
    (hcont : ContinuousAt (fun ε : ℝ => φ fun A => if A ∈ σ.clusters then σ.length A else ε) 0) :
    σ.unrootedDist id T = φ fun A => if A ∈ σ.clusters then σ.length A else 0 := by
  refine tendsto_nhds_unique_of_eventuallyEq (section5_limit σ hH hsub T)
    (hcont.tendsto.mono_left nhdsWithin_le_nhds)
    (eventually_nhdsWithin_of_forall fun ε (hε : 0 < ε) => ?_)
  obtain ⟨τ, hτ, hlen⟩ := lim_exists_resolution σ hH hε
  dsimp only
  rw [← hlen, ← hφ τ hτ, ← hτ]
  rfl

/-- Source: vu_le2026_adr11, “ADR11/Nonbinary.lean:116 ADR11.lim_threeTaxa_unresolved”. -/
theorem lim_threeTaxa_unresolved (σ : SpeciesTree (Fin 3)) (hσ : σ.clusters = hierarchyOf ∅) :
    σ.rootedDist id (rootedTree3 {0, 1}) = 1 / 3 ∧ σ.rootedDist id (rootedTree3 {0, 2}) = 1 / 3 ∧
      σ.rootedDist id (rootedTree3 {1, 2}) = 1 / 3 := by
  have hH : IsHierarchy clusters3 := ⟨by decide, by decide, by decide, by decide⟩
  have hsub : σ.clusters ⊆ clusters3 := by rw [hσ]; decide
  have h01 : ({0, 1} : Finset (Fin 3)) ∉ σ.clusters := by rw [hσ]; decide
  have hc : Continuous fun ε : ℝ =>
      exp (-if ({0, 1} : Finset (Fin 3)) ∈ σ.clusters then σ.length {0, 1} else ε) :=
    (lim_continuous_length σ {0, 1}).neg.rexp
  have h0 : exp (-if ({0, 1} : Finset (Fin 3)) ∈ σ.clusters then σ.length {0, 1} else 0) = 1 := by
    rw [ite_eq_right h01, neg_zero, exp_zero]
  refine ⟨?_, ?_, ?_⟩
  · rw [lim_rootedDist_eq σ hH hsub _ (fun ℓ => 1 - 2 / 3 * exp (-ℓ {0, 1}))
      (fun τ hτ => (equation1 τ hτ).1)
      (continuous_const.sub (continuous_const.mul hc)).continuousAt]
    dsimp only
    rw [h0]
    norm_num
  · rw [lim_rootedDist_eq σ hH hsub _ (fun ℓ => 1 / 3 * exp (-ℓ {0, 1}))
      (fun τ hτ => (equation1 τ hτ).2.1) (continuous_const.mul hc).continuousAt]
    dsimp only
    rw [h0, mul_one]
  · rw [lim_rootedDist_eq σ hH hsub _ (fun ℓ => 1 / 3 * exp (-ℓ {0, 1}))
      (fun τ hτ => (equation1 τ hτ).2.2.1) (continuous_const.mul hc).continuousAt]
    dsimp only
    rw [h0, mul_one]

/-- Source: vu_le2026_adr11, “ADR11/Nonbinary.lean:151 ADR11.section5_threeTaxa”. -/
theorem section5_threeTaxa (σ σ' : SpeciesTree (Fin 3)) (hσ : σ.clusters = hierarchyOf ∅)
    (hσ' : σ'.clusters = clusters3) :
    (σ.rootedDist id (rootedTree3 {0, 1}) = 1 / 3 ∧ σ.rootedDist id (rootedTree3 {0, 2}) = 1 / 3 ∧
        σ.rootedDist id (rootedTree3 {1, 2}) = 1 / 3) ∧
      (1 / 3 < σ'.rootedDist id (rootedTree3 {0, 1}) ∧
        σ'.rootedDist id (rootedTree3 {0, 2}) < 1 / 3 ∧
        σ'.rootedDist id (rootedTree3 {1, 2}) < 1 / 3) := by
  refine ⟨lim_threeTaxa_unresolved σ hσ, ?_⟩
  obtain ⟨e₁, e₂, e₃, -, -⟩ := equation1 σ' hσ'
  have hX : exp (-σ'.length {0, 1}) < 1 := by
    rw [Real.exp_lt_one_iff, neg_lt_zero]
    exact σ'.length_pos {0, 1} (by rw [hσ']; decide) (by decide)
  rw [e₁, e₂, e₃]
  refine ⟨?_, ?_, ?_⟩ <;> linarith

/-- Source: vu_le2026_adr11, “ADR11/Nonbinary.lean:173 ADR11.lim_fourTaxa_quartets”. -/
theorem lim_fourTaxa_quartets (σ : SpeciesTree (Fin 4)) (hσ : σ.clusters ⊆ caterpillar4) :
    σ.unrootedDist id (treeOfClusters {{0, 1}}) =
        1 - 2 / 3 * exp (-if ({0, 1} : Finset (Fin 4)) ∈ σ.clusters then σ.length {0, 1} else 0) ∧
      σ.unrootedDist id (treeOfClusters {{0, 2}}) =
        1 / 3 * exp (-if ({0, 1} : Finset (Fin 4)) ∈ σ.clusters then σ.length {0, 1} else 0) ∧
      σ.unrootedDist id (treeOfClusters {{0, 3}}) =
        1 / 3 * exp (-if ({0, 1} : Finset (Fin 4)) ∈ σ.clusters then σ.length {0, 1} else 0) := by
  have hH : IsHierarchy caterpillar4 := ⟨by decide, by decide, by decide, by decide⟩
  have hc : Continuous fun ε : ℝ =>
      exp (-if ({0, 1} : Finset (Fin 4)) ∈ σ.clusters then σ.length {0, 1} else ε) :=
    (lim_continuous_length σ {0, 1}).neg.rexp
  exact ⟨lim_unrootedDist_eq σ hH hσ _ (fun ℓ => 1 - 2 / 3 * exp (-ℓ {0, 1}))
      (fun τ hτ => (fourTaxa_caterpillar τ hτ).1)
      (continuous_const.sub (continuous_const.mul hc)).continuousAt,
    lim_unrootedDist_eq σ hH hσ _ (fun ℓ => 1 / 3 * exp (-ℓ {0, 1}))
      (fun τ hτ => (fourTaxa_caterpillar τ hτ).2.1) (continuous_const.mul hc).continuousAt,
    lim_unrootedDist_eq σ hH hσ _ (fun ℓ => 1 / 3 * exp (-ℓ {0, 1}))
      (fun τ hτ => (fourTaxa_caterpillar τ hτ).2.2) (continuous_const.mul hc).continuousAt⟩

/-- Source: vu_le2026_adr11, “ADR11/Nonbinary.lean:196 ADR11.lim_four_eq_zero”. -/
theorem port_nonbinary_lim_four_eq_zero (σ : SpeciesTree (Fin 4))
    (h : σ.unrootedDist id (treeOfClusters {{0, 1}}) +
      σ.unrootedDist id (treeOfClusters {{0, 2}}) +
      σ.unrootedDist id (treeOfClusters {{0, 3}}) = 1) {U : Finset (Finset (Fin 4))}
    (h₁ : U ≠ treeOfClusters {{0, 1}}) (h₂ : U ≠ treeOfClusters {{0, 2}})
    (h₃ : U ≠ treeOfClusters {{0, 3}}) : σ.unrootedDist id U = 0 := by
  have hnn : ∀ T, 0 ≤ σ.unrootedDist id T := fun T =>
    unrootedDistOf_nonneg σ.isHierarchy (fun A hA hAu => (σ.length_pos A hA hAu).le) id T
  have hsum : ∑ T, σ.unrootedDist id T = 1 := unrootedDistOf_sum σ.isHierarchy σ.length id
  have q₁₂ : (treeOfClusters {{0, 1}} : Finset (Finset (Fin 4))) ≠ treeOfClusters {{0, 2}} := by
    decide
  have q₁₃ : (treeOfClusters {{0, 1}} : Finset (Finset (Fin 4))) ≠ treeOfClusters {{0, 3}} := by
    decide
  have q₂₃ : (treeOfClusters {{0, 2}} : Finset (Finset (Fin 4))) ≠ treeOfClusters {{0, 3}} := by
    decide
  have hle := Finset.sum_le_sum_of_subset_of_nonneg (subset_univ ({U, treeOfClusters {{0, 1}},
      treeOfClusters {{0, 2}}, treeOfClusters {{0, 3}}} : Finset (Finset (Finset (Fin 4)))))
    fun T _ _ => hnn T
  rw [hsum, sum_insert (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨h₁, h₂, h₃⟩),
    sum_insert (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨q₁₂, q₁₃⟩),
    sum_insert (by simp only [mem_singleton]; exact q₂₃), sum_singleton] at hle
  linarith [hnn U]

/-- Source: vu_le2026_adr11, “ADR11/Nonbinary.lean:227 ADR11.section5_fourTaxa”. -/
theorem section5_fourTaxa (σ₁ σ₂ σ₃ σ₄ : SpeciesTree (Fin 4))
    (h₁ : σ₁.clusters = hierarchyOf ∅) (h₂ : σ₂.clusters = hierarchyOf {{0, 1, 2}})
    (h₃ : σ₃.clusters = caterpillar4) (h₄ : σ₄.clusters = hierarchyOf {{0, 1}})
    (hx : σ₄.length {0, 1} = σ₃.length {0, 1}) :
    σ₁.unrootedDist id = σ₂.unrootedDist id ∧ σ₃.unrootedDist id = σ₄.unrootedDist id ∧
      σ₄.unrootedDist id (treeOfClusters {{0, 1}}) = 1 - 2 / 3 * exp (-σ₄.length {0, 1}) := by
  have n₁ : ({0, 1} : Finset (Fin 4)) ∉ σ₁.clusters := by rw [h₁]; decide
  have n₂ : ({0, 1} : Finset (Fin 4)) ∉ σ₂.clusters := by rw [h₂]; decide
  obtain ⟨a₁, b₁, c₁⟩ := lim_fourTaxa_quartets σ₁ (by rw [h₁]; decide)
  obtain ⟨a₂, b₂, c₂⟩ := lim_fourTaxa_quartets σ₂ (by rw [h₂]; decide)
  simp only [n₁, n₂, ↓reduceIte, neg_zero, exp_zero] at a₁ b₁ c₁ a₂ b₂ c₂
  have m₄ : ({0, 1} : Finset (Fin 4)) ∈ σ₄.clusters := by rw [h₄]; decide
  obtain ⟨a₄, b₄, c₄⟩ := lim_fourTaxa_quartets σ₄ (by rw [h₄]; decide)
  simp only [m₄, ↓reduceIte] at a₄ b₄ c₄
  obtain ⟨a₃, b₃, c₃⟩ := fourTaxa_caterpillar σ₃ h₃
  refine ⟨funext fun U => ?_, funext fun U => ?_, a₄⟩
  · by_cases e₁ : U = treeOfClusters {{0, 1}}
    · rw [e₁, a₁, a₂]
    by_cases e₂ : U = treeOfClusters {{0, 2}}
    · rw [e₂, b₁, b₂]
    by_cases e₃ : U = treeOfClusters {{0, 3}}
    · rw [e₃, c₁, c₂]
    rw [port_nonbinary_lim_four_eq_zero σ₁ (by rw [a₁, b₁, c₁]; norm_num) e₁ e₂ e₃,
      port_nonbinary_lim_four_eq_zero σ₂ (by rw [a₂, b₂, c₂]; norm_num) e₁ e₂ e₃]
  · by_cases e₁ : U = treeOfClusters {{0, 1}}
    · rw [e₁, a₃, a₄, hx]
    by_cases e₂ : U = treeOfClusters {{0, 2}}
    · rw [e₂, b₃, b₄, hx]
    by_cases e₃ : U = treeOfClusters {{0, 3}}
    · rw [e₃, c₃, c₄, hx]
    rw [port_nonbinary_lim_four_eq_zero σ₃ (by rw [a₃, b₃, c₃]; ring) e₁ e₂ e₃,
      port_nonbinary_lim_four_eq_zero σ₄ (by rw [a₄, b₄, c₄]; ring) e₁ e₂ e₃]

end Rhone.ADR11
