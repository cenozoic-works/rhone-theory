/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.ScalingLimits.CanningsRelabelPathLaw
public import Rhone.MarkovChain.JumpProcesses.GridJumpLaw

/-! # Skorokhod convergence of actual Cannings ancestral paths -/

@[expose] public section

namespace Rhone.MarkovChain

open Finset Filter Topology MeasureTheory
open External.RandomTrees.Skorokhod

namespace CanningsModel

variable {Ω : ℕ → Type*} [∀ N, Fintype (Ω N)]
variable {α : Type} [Fintype α] [DecidableEq α]

local notation "S" => Finpartition (univ : Finset α)

set_option maxHeartbeats 1200000 in
/-- Source: mohle_sagitov2001, Thm. 2.1, pp. 1551–1552. -/
theorem tendstoInDistribution_ancestral_integerGridPath_of_generator
    [MetricSpace (Finpartition (univ : Finset α))]
    [SecondCountableTopology (Finpartition (univ : Finset α))]
    [BorelSpace (Finpartition (univ : Finset α))]
    (M : ∀ N, CanningsModel N (Ω N)) (c : ℕ → ℝ) (R : RateChain S)
    (hc : ∀ᶠ N in atTop, 0 < c N) (hc0 : Tendsto c atTop (𝓝 0))
    (hG : Tendsto (fun N => fun π σ : S =>
      ((M N).ancestralMatrix α π σ - if π = σ then 1 else 0) / c N) atTop (𝓝 R.Q))
    {T : ℝ} (hT : 0 < T) [MeasurableSpace (D T S)] [BorelSpace (D T S)]
    {n : ℕ} (e : Fin (n + 1) ≃ S) (x : S) :
    TendstoInDistribution (fun N => integerGridPath (c N) hT) atTop
      (R.finiteJumpHoldPath (k := n) hT id) (fun N => (ancestralChainForAll M α N).pathLaw x)
      (R.jumpHoldLaw x) := by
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
  have hfin := tendstoInDistribution_integerGridPath_of_strict_labels hT hc hc0 hGen x' e hQ
  have hM (N : ℕ) : AEMeasurable (integerGridPath (c N) hT) ((C N).pathLaw x) :=
    (measurable_integerGridPath (c N) hT).aemeasurable
  have hR : AEMeasurable (R.finiteJumpHoldPath (k := n) hT id) (R.jumpHoldLaw x) :=
    (R.measurable_finiteJumpHoldPath hT id).aemeasurable
  refine (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ hM hR).mpr fun φ => ?_
  have hlim := (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
    hfin.forall_aemeasurable hfin.aemeasurable_limit).mp hfin φ
  have hend :
      (∫ p, φ (R'.finiteJumpHoldPath (k := n) hT e p) ∂R'.jumpHoldLaw x') =
        ∫ p, φ (R.finiteJumpHoldPath (k := n) hT id p) ∂R.jumpHoldLaw x := by
    rw [← integral_map hfin.aemeasurable_limit φ.continuous.aestronglyMeasurable]
    have h := R.map_relabel_finiteJumpHoldPath (k := n) e hT x' (id : S → S)
    rw [show e x' = x from e.apply_symm_apply x] at h
    change (∫ p, φ p ∂((R.relabel e).jumpHoldLaw x').map
      ((R.relabel e).finiteJumpHoldPath (k := n) hT ((id : S → S) ∘ e))) = _
    rw [h, integral_map hR φ.continuous.aestronglyMeasurable]
  rw [hend] at hlim
  apply hlim.congr
  intro N
  rw [← integral_map (hfin.forall_aemeasurable N) φ.continuous.aestronglyMeasurable]
  have h := (C N).map_relabel_integerGridPath e (c N) hT x'
  rw [show e x' = x from e.apply_symm_apply x] at h
  change (∫ p, φ p ∂(((C N).relabel e).pathLaw x').map
    (fun w => integerGridPath (c N) hT (fun i => e (w i)))) = _
  rw [h, integral_map (hM N) φ.continuous.aestronglyMeasurable]

open Rhone.Coalescent Rhone.Coalescent.ExchangeablePartition Rhone.Coalescent.MohleSagitov in
/-- Source: mohle_sagitov2001, Thm. 2.1, pp. 1551–1552. -/
theorem exists_xi_tendstoInDistribution_allSamples
    (M : ∀ N, CanningsModel N (Ω N)) (c : ℕ → ℝ)
    (hc : ∀ᶠ N in atTop, 0 < c N) (hc0 : Tendsto c atTop (𝓝 0))
    (hordered : ∀ (r : ℕ) (b : Fin r → ℕ), 0 < r → (∀ i, 2 ≤ b i) → Antitone b →
      ∃ L : ℝ, Tendsto (fun N => (M N).canonicalFactorialMoment b /
        (c N * (N : ℝ) ^ ((∑ i, b i) - r))) atTop (𝓝 L)) :
    ∃ (Ξ : Measure RankedMass) (_ : IsFiniteMeasure Ξ),
      ∀ (β : Type) [Fintype β] [DecidableEq β]
        [MetricSpace (Finpartition (univ : Finset β))]
        [SecondCountableTopology (Finpartition (univ : Finset β))]
        [BorelSpace (Finpartition (univ : Finset β))]
        (T : ℝ) (hT : 0 < T) [MeasurableSpace (D T (Finpartition (univ : Finset β)))]
        [BorelSpace (D T (Finpartition (univ : Finset β)))]
        (x : Finpartition (univ : Finset β)),
        TendstoInDistribution (fun N => integerGridPath (c N) hT) atTop
          ((xiPartitionChain (α := β) Ξ).finiteJumpHoldPath
            (k := Fintype.card (Finpartition (univ : Finset β)) - 1) hT id)
          (fun N => (ancestralChainForAll M β N).pathLaw x)
          ((xiPartitionChain (α := β) Ξ).jumpHoldLaw x) := by
  obtain ⟨Ξ, ⟨hfin, hG, _⟩, _⟩ :=
    existsUnique_xi_generator_limit_with_coordinate_measures M c hc hordered
  let : IsFiniteMeasure Ξ := hfin
  refine ⟨Ξ, hfin, fun β _ _ _ _ _ T hT _ _ x => ?_⟩
  let B := Finpartition (univ : Finset β)
  have hpos : 0 < Fintype.card B := Fintype.card_pos_iff.mpr ⟨x⟩
  have hcard : Fintype.card B = (Fintype.card B - 1) + 1 :=
    (Nat.sub_add_cancel hpos).symm
  let e := (Fintype.equivFinOfCardEq hcard).symm
  exact tendstoInDistribution_ancestral_integerGridPath_of_generator M c _
    hc hc0 (hG β) hT e x

end CanningsModel

end Rhone.MarkovChain
