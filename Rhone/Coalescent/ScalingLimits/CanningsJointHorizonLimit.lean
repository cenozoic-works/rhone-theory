/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.ScalingLimits.CanningsRelabelPathLaw
public import Rhone.MarkovChain.PathConvergence.JointHorizonPath

/-! # Joint compact-horizon limits for Cannings paths -/

@[expose] public section

namespace Rhone.MarkovChain.CanningsModel

open Finset Filter Topology MeasureTheory
open External.RandomTrees.Skorokhod

variable {Ω : ℕ → Type*} [∀ N, Fintype (Ω N)]
variable {α : Type} [Fintype α] [DecidableEq α]

local notation "S" => Finpartition (univ : Finset α)

/-- Source: mohle_sagitov2001, Thm. 2.1, pp. 1551–1552. -/
theorem tendstoInDistribution_ancestral_integerGridPath_family_of_generator {H : Type*}
    [Countable H] [MetricSpace S]
    (M : ∀ N, CanningsModel N (Ω N)) (c : ℕ → ℝ) (R : RateChain S)
    (hc : ∀ᶠ N in atTop, 0 < c N) (hc0 : Tendsto c atTop (𝓝 0))
    (hG : Tendsto (fun N => fun π σ : S =>
      ((M N).ancestralMatrix α π σ - if π = σ then 1 else 0) / c N) atTop (𝓝 R.Q))
    (T : H → ℝ) (hT : ∀ h, 0 < T h) {n : ℕ} (e : Fin (n + 1) ≃ S) (x : S) :
    let : MeasurableSpace (∀ h, D (T h) S) := borel _
    let : BorelSpace (∀ h, D (T h) S) := ⟨rfl⟩
    TendstoInDistribution (fun N w h => integerGridPath (c N) (hT h) w) atTop
      (fun p h => R.finiteJumpHoldPath (k := n) (hT h) id p)
      (fun N => (ancestralChainForAll M α N).pathLaw x) (R.jumpHoldLaw x) := by
  let : MeasurableSpace (∀ h, D (T h) S) := borel _
  let : BorelSpace (∀ h, D (T h) S) := ⟨rfl⟩
  let C (N : ℕ) := ancestralChainForAll M α N
  let C' (N : ℕ) := (C N).relabel e
  let R' := R.relabel e
  let x' := e.symm x
  have hGen : Tendsto (fun N => fun i j =>
      ((C' N).P i j - if i = j then 1 else 0) / c N) atTop (𝓝 R'.Q) := by
    refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
    refine (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hG (e i)) (e j)).congr' ?_
    filter_upwards [eventually_ge_atTop (Fintype.card α)] with N hN
    simp [C, C', FinChain.relabel, ancestralChainForAll, hN, ancestralChain_P, e.apply_eq_iff_eq]
  have hQ : ∀ᶠ N in atTop, ∀ i j, i ≠ j → (C' N).P i j ≠ 0 → e i < e j := by
    filter_upwards [eventually_ge_atTop (Fintype.card α)] with N hN i j hij hp
    have hle : e i ≤ e j := by
      by_contra hn
      exact hp (by simp [C, C', FinChain.relabel, ancestralChainForAll, hN, ancestralChain_P,
        (M N).ancestralMatrix_eq_zero_of_not_refines hn])
    exact lt_of_le_of_ne hle fun he => hij (e.injective he)
  have hfin :=
    tendstoInDistribution_integerGridPath_family_of_strict_labels T hT hc hc0 hGen x' e hQ
  let F (N : ℕ) (w : ℕ → S) (h : H) := integerGridPath (c N) (hT h) w
  let Z (p : (ℕ → S) × (ℕ → ℝ)) (h : H) := R.finiteJumpHoldPath (k := n) (hT h) id p
  have hF (N : ℕ) : Measurable (F N) := by
    apply measurable_pi_of_mem_finiteMeshPaths T
    · intro h
      let : MeasurableSpace (D (T h) S) := borel _
      let : BorelSpace (D (T h) S) := ⟨rfl⟩
      exact measurable_integerGridPath (c N) (hT h)
    · intro w h
      exact finiteArrivalPath_mem_finiteMeshPaths (hT h) _ _
  have hZ : Measurable Z := by
    apply measurable_pi_of_mem_finiteMeshPaths T
    · intro h
      let : MeasurableSpace (D (T h) S) := borel _
      let : BorelSpace (D (T h) S) := ⟨rfl⟩
      exact R.measurable_finiteJumpHoldPath (hT h) id
    · intro p h
      exact finiteArrivalPath_mem_finiteMeshPaths (hT h) _ _
  let f (w : ℕ → Fin (n + 1)) (i : ℕ) := e (w i)
  have hf : Measurable f := Measurable.of_eval fun i =>
    (Measurable.of_discrete (f := (e : Fin (n + 1) → S))).comp (measurable_pi_apply i)
  let g := Prod.map f (id : (ℕ → ℝ) → (ℕ → ℝ))
  have hg : Measurable g := hf.prodMap measurable_id
  refine (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
    (fun N => (hF N).aemeasurable) hZ.aemeasurable).mpr fun φ => ?_
  have hlim := (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
    hfin.forall_aemeasurable hfin.aemeasurable_limit).mp hfin φ
  have hMapZ : (R'.jumpHoldLaw x').map (fun p h => R'.finiteJumpHoldPath (k := n) (hT h) e p) =
      (R.jumpHoldLaw x).map Z := by
    change (R'.jumpHoldLaw x').map (Z ∘ g) = _
    rw [← Measure.map_map hZ hg]
    have h := R.map_relabel_jumpHoldLaw e x'
    rw [show e x' = x from e.apply_symm_apply x] at h
    rw [h]
  have hend :
      (∫ p, φ (fun h => R'.finiteJumpHoldPath (k := n) (hT h) e p) ∂R'.jumpHoldLaw x') =
        ∫ p, φ (Z p) ∂R.jumpHoldLaw x := by
    rw [← integral_map hfin.aemeasurable_limit φ.continuous.aestronglyMeasurable,
      hMapZ, integral_map hZ.aemeasurable φ.continuous.aestronglyMeasurable]
  rw [hend] at hlim
  apply hlim.congr
  intro N
  have hMapF : ((C' N).pathLaw x').map (F N ∘ f) = ((C N).pathLaw x).map (F N) := by
    rw [← Measure.map_map (hF N) hf]
    have h := (C N).map_relabel_pathLaw e x'
    rw [show e x' = x from e.apply_symm_apply x] at h
    rw [h]
  rw [← integral_map (hfin.forall_aemeasurable N) φ.continuous.aestronglyMeasurable]
  change (∫ p, φ p ∂((C' N).pathLaw x').map (F N ∘ f)) =
    ∫ w, φ (F N w) ∂(C N).pathLaw x
  rw [hMapF, integral_map (hF N).aemeasurable φ.continuous.aestronglyMeasurable]

open Rhone.Coalescent Rhone.Coalescent.ExchangeablePartition Rhone.Coalescent.MohleSagitov in
/-- Source: mohle_sagitov2001, Thm. 2.1, pp. 1551–1552. -/
theorem exists_xi_tendstoInDistribution_ancestral_integerHorizons_allSamples
    (M : ∀ N, CanningsModel N (Ω N)) (c : ℕ → ℝ)
    (hc : ∀ᶠ N in atTop, 0 < c N) (hc0 : Tendsto c atTop (𝓝 0))
    (hordered : ∀ (r : ℕ) (b : Fin r → ℕ), 0 < r → (∀ i, 2 ≤ b i) → Antitone b →
      ∃ L : ℝ, Tendsto (fun N => (M N).canonicalFactorialMoment b /
        (c N * (N : ℝ) ^ ((∑ i, b i) - r))) atTop (𝓝 L)) :
    ∃ (Ξ : Measure RankedMass) (_ : IsFiniteMeasure Ξ),
      ∀ (β : Type) [Fintype β] [DecidableEq β]
        [MetricSpace (Finpartition (univ : Finset β))]
        (x : Finpartition (univ : Finset β)),
        let Y := ∀ h : ℕ, D (↑(h + 1 : ℕ)) (Finpartition (univ : Finset β))
        let : MeasurableSpace Y := borel _
        let : BorelSpace Y := ⟨rfl⟩
        let hT (h : ℕ) : (0 : ℝ) < ↑(h + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos _)
        TendstoInDistribution (fun N w h => integerGridPath (c N) (hT h) w) atTop
          (fun p h => (xiPartitionChain (α := β) Ξ).finiteJumpHoldPath
            (k := Fintype.card (Finpartition (univ : Finset β)) - 1) (hT h) id p)
          (fun N => (ancestralChainForAll M β N).pathLaw x)
          ((xiPartitionChain (α := β) Ξ).jumpHoldLaw x) := by
  obtain ⟨Ξ, ⟨hfin, hG, _⟩, _⟩ :=
    existsUnique_xi_generator_limit_with_coordinate_measures M c hc hordered
  let : IsFiniteMeasure Ξ := hfin
  refine ⟨Ξ, hfin, fun β _ _ _ x => ?_⟩
  let A := Finpartition (univ : Finset β)
  have hA : 0 < Fintype.card A := Fintype.card_pos_iff.mpr ⟨x⟩
  have he : Fintype.card A = (Fintype.card A - 1) + 1 := by omega
  let e : Fin ((Fintype.card A - 1) + 1) ≃ A := (Fintype.equivFinOfCardEq he).symm
  exact tendstoInDistribution_ancestral_integerGridPath_family_of_generator M c _
    hc hc0 (hG β) (fun h : ℕ => ((h + 1 : ℕ) : ℝ))
    (fun h => Nat.cast_pos.mpr (Nat.succ_pos h)) e x

end Rhone.MarkovChain.CanningsModel
