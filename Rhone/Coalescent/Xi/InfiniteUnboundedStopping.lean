/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.Xi.InfinitePathStopping

/-! # Strong Markov conditioning at finite stopping times -/

@[expose] public section

namespace Rhone.Coalescent.ExchangeablePartition

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

private theorem exists_nat_ge_time (t : ℝ≥0) : ∃ n : ℕ, t ≤ (n : ℝ≥0) := by
  obtain ⟨n, hn⟩ := exists_nat_gt (t : ℝ)
  exact ⟨n, by exact_mod_cast hn.le⟩

variable [∀ n, MetricSpace (XiPrefixState n)]

private theorem isStoppingTime_min_time {τ : GlobalPartitionPath → ℝ≥0}
    (hτ : IsStoppingTime globalPartitionFiltration (fun p => (τ p : WithTop ℝ≥0)))
    (b : ℝ≥0) :
    IsStoppingTime globalPartitionFiltration (fun p => (↑(min (τ p) b) : WithTop ℝ≥0)) := by
  simpa only [WithTop.coe_min] using hτ.min_const b

/-- Source: ethier_kurtz1986, ch. 4, sec. 2. -/
theorem measurable_globalPartitionPath_stopped {τ : GlobalPartitionPath → ℝ≥0}
    (hτ : IsStoppingTime globalPartitionFiltration (fun p => (τ p : WithTop ℝ≥0))) :
    Measurable[hτ.measurableSpace] (fun p => p.val (τ p)) := by
  intro s hs
  let B (n : ℕ) : Set GlobalPartitionPath := {p | (τ p : WithTop ℝ≥0) ≤ (n : ℝ≥0)}
  let f (n : ℕ) (p : GlobalPartitionPath) := p.val (min (τ p) (n : ℝ≥0))
  have he : (fun p => p.val (τ p)) ⁻¹' s = ⋃ n, f n ⁻¹' s ∩ B n := by
    ext p
    change p.val (τ p) ∈ s ↔ p ∈ ⋃ n, f n ⁻¹' s ∩ B n
    rw [Set.mem_iUnion]
    constructor
    · intro hp
      obtain ⟨n, hn⟩ := exists_nat_ge_time (τ p)
      exact ⟨n, by simpa only [f, Set.mem_preimage, min_eq_left hn] using hp,
        WithTop.coe_le_coe.mpr hn⟩
    · rintro ⟨n, hp, hb⟩
      simpa only [f, Set.mem_preimage, min_eq_left (WithTop.coe_le_coe.mp hb)] using hp
  rw [he]
  refine MeasurableSet.iUnion fun n => ?_
  have hτn := isStoppingTime_min_time hτ (n : ℝ≥0)
  have hmono : hτn.measurableSpace ≤ hτ.measurableSpace :=
    hτn.measurableSpace_mono hτ (fun p => WithTop.coe_le_coe.mpr (min_le_left (τ p) _))
  have hm : Measurable[hτ.measurableSpace] (f n) :=
    (measurable_globalPartitionPath_boundedStopped hτn
      (fun p => min_le_right (τ p) (n : ℝ≥0))).mono hmono le_rfl
  exact (hs.preimage hm).inter (hτ.measurableSet_le' (n : ℝ≥0))

/-- Source: ethier_kurtz1986, ch. 4, sec. 2. -/
theorem measurable_globalPartitionPath_stopped_future {τ : GlobalPartitionPath → ℝ≥0}
    (hτ : IsStoppingTime globalPartitionFiltration (fun p => (τ p : WithTop ℝ≥0)))
    (d : ℝ≥0) : Measurable (fun p : GlobalPartitionPath => p.val (τ p + d)) := by
  have ht : Measurable τ := hτ.measurable'.untopA
  exact measurable_globalPartitionPath_jointEval.comp (measurable_id.prodMk (ht.add_const d))

variable (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ]

/-- Source: ethier_kurtz1986, ch. 4, sec. 2. -/
theorem condExp_xiGlobalPartitionPathLaw_stopped_future
    {τ : GlobalPartitionPath → ℝ≥0}
    (hτ : IsStoppingTime globalPartitionFiltration (fun p => (τ p : WithTop ℝ≥0)))
    (d : ℝ≥0) (g : EInf → ℝ) (hg : Measurable g) (C : ℝ) (hC : ∀ x, ‖g x‖ ≤ C) :
    (xiGlobalPartitionPathLaw Ξ)[(fun p => g (p.val (τ p + d))) | hτ.measurableSpace]
      =ᵐ[xiGlobalPartitionPathLaw Ξ] fun p => xiTransitionExpectation Ξ d g (p.val (τ p)) := by
  let μ := xiGlobalPartitionPathLaw Ξ
  let F (p : GlobalPartitionPath) := xiTransitionExpectation Ξ d g (p.val (τ p))
  let G (p : GlobalPartitionPath) := g (p.val (τ p + d))
  have hF : Measurable[hτ.measurableSpace] F :=
    (measurable_xiTransitionExpectation Ξ d hg).comp (measurable_globalPartitionPath_stopped hτ)
  have hG : Measurable G := hg.comp (measurable_globalPartitionPath_stopped_future hτ d)
  have hi : Integrable F μ := Integrable.of_bound
    (hF.mono hτ.measurableSpace_le le_rfl).aestronglyMeasurable
    C (Eventually.of_forall fun _ => norm_xiTransitionExpectation_le Ξ d hC _)
  have hj : Integrable G μ := Integrable.of_bound hG.aestronglyMeasurable
    C (Eventually.of_forall fun _ => hC _)
  change μ[G | hτ.measurableSpace] =ᵐ[μ] F
  symm
  apply ae_eq_condExp_of_forall_setIntegral_eq hτ.measurableSpace_le hj
    (fun _ _ _ => hi.integrableOn) _ hF.aestronglyMeasurable
  intro A hA _
  let S (n : ℕ) : Set GlobalPartitionPath := A ∩ {p | (τ p : WithTop ℝ≥0) ≤ (n : ℝ≥0)}
  have hSm (n : ℕ) : MeasurableSet[hτ.measurableSpace] (S n) :=
    hA.inter (hτ.measurableSet_le' (n : ℝ≥0))
  have hSa (n : ℕ) : MeasurableSet (S n) := hτ.measurableSpace_le _ (hSm n)
  have hmono : Monotone S := by
    intro m n hmn p hp
    refine ⟨hp.1, ?_⟩
    change (τ p : WithTop ℝ≥0) ≤ (n : ℝ≥0)
    have hp2 : (τ p : WithTop ℝ≥0) ≤ (m : ℝ≥0) := hp.2
    exact hp2.trans (WithTop.coe_le_coe.mpr (by exact_mod_cast hmn))
  have hu : ⋃ n, S n = A := by
    ext p
    rw [Set.mem_iUnion]
    constructor
    · rintro ⟨n, hp⟩
      exact hp.1
    · intro hp
      obtain ⟨n, hn⟩ := exists_nat_ge_time (τ p)
      exact ⟨n, hp, WithTop.coe_le_coe.mpr hn⟩
  have he (n : ℕ) : ∫ p in S n, F p ∂μ = ∫ p in S n, G p ∂μ := by
    let τn (p : GlobalPartitionPath) := min (τ p) (n : ℝ≥0)
    have hτn : IsStoppingTime globalPartitionFiltration (fun p => (τn p : WithTop ℝ≥0)) :=
      isStoppingTime_min_time hτ (n : ℝ≥0)
    have hSn : MeasurableSet[hτn.measurableSpace] (S n) := by
      have hs := (hτ.measurableSet_inter_le_const_iff A (n : ℝ≥0)).mp (hSm n)
      simpa only [τn, WithTop.coe_min] using hs
    let Fn (p : GlobalPartitionPath) := xiTransitionExpectation Ξ d g (p.val (τn p))
    let Gn (p : GlobalPartitionPath) := g (p.val (τn p + d))
    have hGn : Integrable Gn μ := Integrable.of_bound
      (hg.comp (measurable_globalPartitionPath_stopped_future hτn d)).aestronglyMeasurable
      C (Eventually.of_forall fun _ => hC _)
    have hbounded : μ[Gn | hτn.measurableSpace] =ᵐ[μ] Fn :=
      condExp_xiGlobalPartitionPathLaw_boundedStopped_future Ξ hτn
        (fun p => min_le_right (τ p) (n : ℝ≥0)) d g hg C hC
    have hloc {p : GlobalPartitionPath} (hp : p ∈ S n) : τn p = τ p :=
      min_eq_left (WithTop.coe_le_coe.mp hp.2)
    calc
      ∫ p in S n, F p ∂μ = ∫ p in S n, Fn p ∂μ :=
        setIntegral_congr_fun (hSa n) (fun p hp => by simp only [F, Fn, hloc hp])
      _ = ∫ p in S n, μ[Gn | hτn.measurableSpace] p ∂μ :=
        setIntegral_congr_ae (hSa n) (hbounded.symm.mono fun _ h _ => h)
      _ = ∫ p in S n, Gn p ∂μ := setIntegral_condExp hτn.measurableSpace_le hGn hSn
      _ = ∫ p in S n, G p ∂μ :=
        setIntegral_congr_fun (hSa n) (fun p hp => by simp only [G, Gn, hloc hp])
  have hlimF := tendsto_setIntegral_of_monotone hSa hmono hi.integrableOn
  have hlimG := tendsto_setIntegral_of_monotone hSa hmono hj.integrableOn
  rw [hu] at hlimF hlimG
  exact tendsto_nhds_unique hlimF (hlimG.congr fun n => (he n).symm)

end Rhone.Coalescent.ExchangeablePartition
