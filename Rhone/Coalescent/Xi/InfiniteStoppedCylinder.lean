/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.Xi.InfiniteUnboundedStopping
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-! # Strong Markov conditioning for future cylinders -/

@[expose] public section

namespace Rhone.Coalescent.ExchangeablePartition
open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal

variable [∀ n, MetricSpace (XiPrefixState n)]

private theorem isStoppingTime_add_delay {τ : GlobalPartitionPath → ℝ≥0}
    (hτ : IsStoppingTime globalPartitionFiltration (fun p => (τ p : WithTop ℝ≥0)))
    (d : ℝ≥0) :
    IsStoppingTime globalPartitionFiltration (fun p => ((τ p + d : ℝ≥0) : WithTop ℝ≥0)) := by
  intro t
  by_cases hd : d ≤ t
  · have he : {p : GlobalPartitionPath | ((τ p + d : ℝ≥0) : WithTop ℝ≥0) ≤ t} =
        {p : GlobalPartitionPath | (τ p : WithTop ℝ≥0) ≤ t - d} := by
      ext p
      change ((τ p + d : ℝ≥0) : WithTop ℝ≥0) ≤ (t : WithTop ℝ≥0) ↔
        (τ p : WithTop ℝ≥0) ≤ ((t - d : ℝ≥0) : WithTop ℝ≥0)
      exact WithTop.coe_le_coe.trans ((le_tsub_iff_right hd).symm.trans
        WithTop.coe_le_coe.symm)
    rw [he]
    exact globalPartitionFiltration.mono tsub_le_self _ (hτ (t - d))
  · have he : {p : GlobalPartitionPath | ((τ p + d : ℝ≥0) : WithTop ℝ≥0) ≤ t} = ∅ := by
      ext p
      simp only [Set.mem_ofPred_eq, WithTop.coe_le_coe, Set.mem_empty_iff_false, iff_false]
      exact fun hp => hd (le_trans le_add_self hp)
    rw [he]
    exact @MeasurableSet.empty _ (globalPartitionFiltration t)

/-- Source: ethier_kurtz1986, ch. 4, sec. 2. -/
noncomputable def xiFutureCylinder (p : GlobalPartitionPath) (t : ℝ≥0) :
    List (ℝ≥0 × (EInf → ℝ)) → ℝ
  | [] => 1
  | (d, g) :: l => g (p.val (t + d)) * xiFutureCylinder p (t + d) l

variable (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ]

/-- Source: ethier_kurtz1986, ch. 4, sec. 2. -/
noncomputable def xiCylinderExpectation : List (ℝ≥0 × (EInf → ℝ)) → EInf → ℝ
  | [] => fun _ => 1
  | (d, g) :: l =>
      xiTransitionExpectation Ξ d (fun x => g x * xiCylinderExpectation l x)

omit [∀ n, MetricSpace (XiPrefixState n)] in
private theorem xiCylinderExpectation_measurable_bounded
    (l : List (ℝ≥0 × (EInf → ℝ)))
    (hl : ∀ q ∈ l, Measurable q.2 ∧ ∃ C : ℝ, ∀ x, ‖q.2 x‖ ≤ C) :
    Measurable (xiCylinderExpectation Ξ l) ∧
      ∃ C : ℝ, ∀ x, ‖xiCylinderExpectation Ξ l x‖ ≤ C := by
  induction l with
  | nil => exact ⟨measurable_const, 1, fun _ => norm_one.le⟩
  | cons a l ih =>
    obtain ⟨hg, C, hC⟩ := hl a List.mem_cons_self
    obtain ⟨hlm, D, hD⟩ := ih fun q hq => hl q (List.mem_cons_of_mem a hq)
    refine ⟨measurable_xiTransitionExpectation Ξ a.1 (hg.mul hlm), C * D, fun x => ?_⟩
    change ‖xiTransitionExpectation Ξ a.1 (fun y => a.2 y * xiCylinderExpectation Ξ l y) x‖ ≤ C * D
    apply norm_xiTransitionExpectation_le Ξ a.1 _ x
    intro y
    rw [norm_mul]
    exact mul_le_mul (hC y) (hD y) (norm_nonneg _) ((norm_nonneg _).trans (hC y))

private theorem xiFutureCylinder_measurable_bounded
    (l : List (ℝ≥0 × (EInf → ℝ)))
    (hl : ∀ q ∈ l, Measurable q.2 ∧ ∃ C : ℝ, ∀ x, ‖q.2 x‖ ≤ C)
    {τ : GlobalPartitionPath → ℝ≥0}
    (hτ : IsStoppingTime globalPartitionFiltration (fun p => (τ p : WithTop ℝ≥0))) :
    Measurable (fun p => xiFutureCylinder p (τ p) l) ∧
      ∃ C : ℝ, ∀ p, ‖xiFutureCylinder p (τ p) l‖ ≤ C := by
  induction l generalizing τ with
  | nil => exact ⟨measurable_const, 1, fun _ => norm_one.le⟩
  | cons a l ih =>
    obtain ⟨hg, C, hC⟩ := hl a List.mem_cons_self
    obtain ⟨hlm, D, hD⟩ := ih (fun q hq => hl q (List.mem_cons_of_mem a hq))
      (isStoppingTime_add_delay hτ a.1)
    refine ⟨(hg.comp (measurable_globalPartitionPath_stopped_future hτ a.1)).mul hlm,
      C * D, fun p => ?_⟩
    change ‖a.2 (p.val (τ p + a.1)) * xiFutureCylinder p (τ p + a.1) l‖ ≤ C * D
    rw [norm_mul]
    exact mul_le_mul (hC _) (hD p) (norm_nonneg _)
      ((norm_nonneg _).trans (hC (p.val (τ p + a.1))))

/-- Source: ethier_kurtz1986, ch. 4, sec. 2. -/
theorem condExp_xiGlobalPartitionPathLaw_stopped_cylinder
    (l : List (ℝ≥0 × (EInf → ℝ)))
    (hl : ∀ q ∈ l, Measurable q.2 ∧ ∃ C : ℝ, ∀ x, ‖q.2 x‖ ≤ C)
    {τ : GlobalPartitionPath → ℝ≥0}
    (hτ : IsStoppingTime globalPartitionFiltration (fun p => (τ p : WithTop ℝ≥0))) :
    (xiGlobalPartitionPathLaw Ξ)[(fun p => xiFutureCylinder p (τ p) l) | hτ.measurableSpace]
      =ᵐ[xiGlobalPartitionPathLaw Ξ] fun p => xiCylinderExpectation Ξ l (p.val (τ p)) := by
  let μ := xiGlobalPartitionPathLaw Ξ
  induction l generalizing τ with
  | nil =>
    change μ[(fun _ => (1 : ℝ)) | hτ.measurableSpace] =ᵐ[μ] fun _ => 1
    rw [condExp_const hτ.measurableSpace_le]
  | cons a l ih =>
    obtain ⟨hg, C, hC⟩ := hl a List.mem_cons_self
    have htail (q) (hq : q ∈ l) := hl q (List.mem_cons_of_mem a hq)
    let σ (p : GlobalPartitionPath) := τ p + a.1
    have hσ : IsStoppingTime globalPartitionFiltration (fun p => (σ p : WithTop ℝ≥0)) :=
      isStoppingTime_add_delay hτ a.1
    have hle : hτ.measurableSpace ≤ hσ.measurableSpace :=
      hτ.measurableSpace_mono hσ (fun _ => WithTop.coe_le_coe.mpr le_self_add)
    let F (p : GlobalPartitionPath) := a.2 (p.val (σ p))
    let G (p : GlobalPartitionPath) := xiFutureCylinder p (σ p) l
    let H (p : GlobalPartitionPath) := xiCylinderExpectation Ξ l (p.val (σ p))
    have hF : Measurable[hσ.measurableSpace] F :=
      hg.comp (measurable_globalPartitionPath_stopped hσ)
    obtain ⟨hG, D, hD⟩ := xiFutureCylinder_measurable_bounded l htail hσ
    have hGi : Integrable G μ := Integrable.of_bound hG.aestronglyMeasurable D
      (Eventually.of_forall hD)
    have hFGi : Integrable (F * G) μ := by
      refine Integrable.of_bound
        ((hF.mono hσ.measurableSpace_le le_rfl).mul hG).aestronglyMeasurable
        (C * D) (Eventually.of_forall fun p => ?_)
      change ‖a.2 (p.val (σ p)) * G p‖ ≤ C * D
      rw [norm_mul]
      exact mul_le_mul (hC _) (hD p) (norm_nonneg _)
        ((norm_nonneg _).trans (hC (p.val (σ p))))
    have hPull : μ[F * G | hσ.measurableSpace] =ᵐ[μ] F * H := by
      exact (condExp_mul_of_stronglyMeasurable_left hF.stronglyMeasurable hFGi hGi).trans
        ((ih htail hσ).mono fun p hp => by change F p * _ = F p * _; rw [hp])
    obtain ⟨hHm, E, hE⟩ := xiCylinderExpectation_measurable_bounded Ξ l htail
    let g (x : EInf) := a.2 x * xiCylinderExpectation Ξ l x
    have hgm : Measurable g := hg.mul hHm
    have hCg (x : EInf) : ‖g x‖ ≤ C * E := by
      simp only [g, norm_mul]
      exact mul_le_mul (hC x) (hE x) (norm_nonneg _) ((norm_nonneg _).trans (hC x))
    calc
      μ[(fun p => xiFutureCylinder p (τ p) (a :: l)) | hτ.measurableSpace]
          =ᵐ[μ] μ[μ[F * G | hσ.measurableSpace] | hτ.measurableSpace] :=
        (condExp_condExp_of_le hle hσ.measurableSpace_le (f := F * G)).symm
      _ =ᵐ[μ] μ[F * H | hτ.measurableSpace] := condExp_congr_ae hPull
      _ =ᵐ[μ] fun p => xiCylinderExpectation Ξ (a :: l) (p.val (τ p)) :=
        condExp_xiGlobalPartitionPathLaw_stopped_future Ξ hτ a.1 g hgm (C * E) hCg

end Rhone.Coalescent.ExchangeablePartition
