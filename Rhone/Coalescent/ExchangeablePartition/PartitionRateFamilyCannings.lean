/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.ScalingLimits.CanningsSamplingConsistency
public import Rhone.Coalescent.ExchangeablePartition.PartitionRateFamily
public import Rhone.Coalescent.MohleSagitov.OrderedMoments

/-! # The limiting ancestral generators of a Cannings sequence form a partition rate family -/

@[expose] public section

namespace Rhone.Coalescent.PartitionRateFamily

open Finset Filter Topology MarkovChain MeasureTheory Rhone.MarkovChain
open Rhone.MarkovChain.CanningsModel
open Rhone.Coalescent

/-- Source: mohle_sagitov1999_preprint, eq. (4), p. 2; mohle_sagitov1999_preprint, eq. (16), p. 4. -/
theorem rateChain_lumps_restrictAlong
    {Ω : ℕ → Type*} [∀ N, Fintype (Ω N)]
    (M : ∀ N, CanningsModel N (Ω N)) (c : ℕ → ℝ) {m n : ℕ}
    (Rn : RateChain (Finpartition (univ : Finset (Fin n))))
    (Rm : RateChain (Finpartition (univ : Finset (Fin m))))
    (hn : Tendsto (fun N => fun π σ =>
      ((M N).ancestralMatrix (Fin n) π σ - if π = σ then 1 else 0) / c N) atTop (𝓝 Rn.Q))
    (hm : Tendsto (fun N => fun π σ =>
      ((M N).ancestralMatrix (Fin m) π σ - if π = σ then 1 else 0) / c N) atTop (𝓝 Rm.Q))
    (f : Fin m ↪ Fin n) : Rn.Lumps (restrictAlong f) Rm := by
  intro x t
  have hL : Tendsto (fun N => ∑ y ∈ univ.filter (fun y => restrictAlong f y = t),
      (((M N).ancestralMatrix (Fin n) x y - if x = y then 1 else 0) / c N)) atTop
      (𝓝 (∑ y ∈ univ.filter (fun y => restrictAlong f y = t), Rn.Q x y)) :=
    tendsto_finsetSum _ fun y _ =>
      tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hn x) y
  have hR := tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hm (restrictAlong f x)) t
  refine tendsto_nhds_unique hL (hR.congr' ?_)
  filter_upwards [eventually_ge_atTop n] with N hN
  rw [← Finset.sum_div, Finset.sum_sub_distrib,
    (M N).ancestralMatrix_lumps_restrictAlong hN f x t]
  simp only [Finset.sum_ite_eq, mem_filter, mem_univ, true_and]

/-- Source: mohle_sagitov1999_preprint, Thm. 2.1, p. 5; berestycki2009, sec. 1.1, p. 9. -/
theorem existsUnique_partitionRateFamily_of_orderedCentralMoments
    {Ω : ℕ → Type*} [∀ N, Fintype (Ω N)]
    (M : ∀ N, CanningsModel N (Ω N)) (c : ℕ → ℝ)
    (hc : ∀ᶠ N in atTop, 0 < c N)
    (hordered : ∀ (r : ℕ) (b : Fin r → ℕ), 0 < r → (∀ i, 2 ≤ b i) → Antitone b →
      ∃ L : ℝ, Tendsto (fun N => (M N).canonicalFactorialMoment b /
        (c N * (N : ℝ) ^ ((∑ i, b i) - r))) atTop (𝓝 L)) :
    ∃! F : PartitionRateFamily, ∀ n : ℕ, Tendsto (fun N => fun π σ =>
      ((M N).ancestralMatrix (Fin n) π σ - if π = σ then 1 else 0) / c N) atTop
      (𝓝 (F.chains n).Q) := by
  have hex := fun n : ℕ =>
    existsUnique_ancestralRateChain_generatorLimit_of_orderedCentralMoments
      (α := Fin n) M c hc hordered
  choose R hR hRu using hex
  refine ⟨⟨R, fun {m n} e => rateChain_lumps_restrictAlong M c (R n) (R m) (hR n) (hR m) e⟩,
    hR, ?_⟩
  intro F' hF'
  have h : F'.chains = R := funext fun n => hRu n _ (hF' n)
  cases F'
  cases h
  rfl

/-- Source: mohle_sagitov1999_preprint, Thm. 2.1, p. 5; berestycki2009, sec. 1.1, p. 9. -/
theorem exists_partitionRateFamily_infiniteProcess_of_orderedCentralMoments
    {Ω : ℕ → Type*} [∀ N, Fintype (Ω N)]
    (M : ∀ N, CanningsModel N (Ω N)) (c : ℕ → ℝ)
    (hc : ∀ᶠ N in atTop, 0 < c N)
    (hordered : ∀ (r : ℕ) (b : Fin r → ℕ), 0 < r → (∀ i, 2 ≤ b i) → Antitone b →
      ∃ L : ℝ, Tendsto (fun N => (M N).canonicalFactorialMoment b /
        (c N * (N : ℝ) ^ ((∑ i, b i) - r))) atTop (𝓝 L)) :
    ∃ F : PartitionRateFamily, Coarsens F ∧ IsProbabilityMeasure (processLaw F) ∧
      ∀ n : ℕ, Tendsto (fun N => fun π σ =>
        ((M N).ancestralMatrix (Fin n) π σ - if π = σ then 1 else 0) / c N) atTop
        (𝓝 (F.chains n).Q) := by
  obtain ⟨F, hF, _⟩ := existsUnique_partitionRateFamily_of_orderedCentralMoments M c hc hordered
  refine ⟨F, ?_, processLaw_probability F, hF⟩
  intro n π σ hπσ
  have h1 := tendsto_pi_nhds.mp (tendsto_pi_nhds.mp (hF n) π) σ
  have hne : π ≠ σ := fun h => hπσ (h ▸ le_refl _)
  simp only [hne, ↓reduceIte, sub_zero, (M _).ancestralMatrix_eq_zero_of_not_refines hπσ,
    zero_div] at h1
  exact tendsto_nhds_unique h1 tendsto_const_nhds

end Rhone.Coalescent.PartitionRateFamily
