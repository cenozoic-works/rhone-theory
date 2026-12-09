/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Probability.Skorokhod.DyadicStoppingTime
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Passing Markov identities to finite stopping times in discrete state space -/

@[expose] public section

namespace Rhone.MarkovChain

open MeasureTheory Filter Topology
open scoped NNReal Function

theorem countable_range_dyadicCeilTime (m : ℕ) :
    (Set.range (dyadicCeilTime m)).Countable := by
  apply (Set.countable_range (fun n : ℕ => (n : ℝ≥0) / (2 : ℝ≥0) ^ m)).mono
  rintro _ ⟨t, rfl⟩
  exact ⟨⌈(t : ℝ) * (2 : ℝ) ^ m⌉₊, rfl⟩

variable {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
variable {F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω)}

theorem measurable_stoppingTime_comp_of_countable_range {A : Type*} [MeasurableSpace A]
    {τ : Ω → ℝ≥0} (hτ : IsStoppingTime F (fun p => (τ p : WithTop ℝ≥0)))
    (hRange : (Set.range τ).Countable) {Y : ℝ≥0 → Ω → A} (hY : ∀ t, Measurable (Y t)) :
    Measurable (fun p => Y (τ p) p) := by
  let _ := hRange.to_subtype
  intro B hB
  have hEq : (fun p => Y (τ p) p) ⁻¹' B =
      ⋃ t : Set.range τ, (Y t.val ⁻¹' B) ∩ {p | (τ p : WithTop ℝ≥0) = t.val} := by
    ext p
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq,
      WithTop.coe_eq_coe]
    exact ⟨fun hp => ⟨⟨τ p, ⟨p, rfl⟩⟩, hp, rfl⟩, fun ⟨_, hp, h⟩ => h.symm ▸ hp⟩
  rw [hEq]
  exact MeasurableSet.iUnion fun t => (hY t.val hB).inter (F.le _ _ (hτ.measurableSet_eq _))

section StoppedMeasurability

variable [TopologicalSpace S] [TopologicalSpace.PseudoMetrizableSpace S] [BorelSpace S]
variable {X : ℝ≥0 → Ω → S} (hX : ∀ t, Measurable[F t] (X t))
variable (hRight : ∀ p, IsRightContinuous (fun t => X t p))
variable {τ : Ω → ℝ≥0} (hτ : IsStoppingTime F (fun p => (τ p : WithTop ℝ≥0)))

include hX hRight hτ in
private theorem measurable_stoppingTime_min_of_rightContinuous (t : ℝ≥0) :
    Measurable[F t] (fun p => X (min (τ p) t) p) := by
  let τm (m : ℕ) (p : Ω) := min (dyadicCeilTime m (τ p)) t
  refine @measurable_of_tendsto_metrizable Ω S (F t) _ _ _ _
    (fun m p => X (τm m p) p) _ ?_ ?_
  · intro m B hB
    have hStop : IsStoppingTime F (fun p => (τm m p : WithTop ℝ≥0)) := by
      simpa only [τm, WithTop.coe_min] using (isStoppingTime_dyadicCeilTime hτ m).min_const t
    have hR : (Set.range (τm m)).Countable :=
      ((countable_range_dyadicCeilTime m).image (fun u => min u t)).mono
        (by rintro _ ⟨p, rfl⟩; exact ⟨dyadicCeilTime m (τ p), ⟨τ p, rfl⟩, rfl⟩)
    let _ := hR.to_subtype
    have hEq : (fun p => X (τm m p) p) ⁻¹' B =
        ⋃ u : Set.range (τm m), (X u.val ⁻¹' B) ∩ {p | (τm m p : WithTop ℝ≥0) = u.val} := by
      ext p
      simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq,
        WithTop.coe_eq_coe]
      exact ⟨fun hp => ⟨⟨τm m p, ⟨p, rfl⟩⟩, hp, rfl⟩, fun ⟨_, hp, he⟩ => he.symm ▸ hp⟩
    rw [hEq]
    exact MeasurableSet.iUnion fun u => by
      have hu : u.val ≤ t := by
        obtain ⟨p, hp⟩ := u.prop
        rw [← hp]
        exact min_le_right _ _
      exact F.mono hu _ ((hX u.val hB).inter (hStop.measurableSet_eq u.val))
  · apply tendsto_pi_nhds.mpr
    intro p
    exact tendsto_comp_of_rightContinuous_of_eventually_ge (hRight p)
      ((tendsto_dyadicCeilTime (τ p)).min tendsto_const_nhds)
      (Eventually.of_forall fun m => min_le_min (le_dyadicCeilTime m (τ p)) le_rfl)

include hX hRight in
theorem measurable_stopped_of_rightContinuous :
    Measurable[hτ.measurableSpace] (fun p => X (τ p) p) := by
  intro B hB
  let E := (fun p => X (τ p) p) ⁻¹' B
  have hPiece (t : ℝ≥0) :
      MeasurableSet[F t] (E ∩ {p | (τ p : WithTop ℝ≥0) ≤ t}) := by
    have hm := (measurable_stoppingTime_min_of_rightContinuous hX hRight hτ t) hB
    have he : E ∩ {p | (τ p : WithTop ℝ≥0) ≤ t} =
        (fun p => X (min (τ p) t) p) ⁻¹' B ∩ {p | (τ p : WithTop ℝ≥0) ≤ t} := by
      ext p
      simp only [E, Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, WithTop.coe_le_coe]
      exact and_congr_left fun hp => by rw [min_eq_left hp]
    rw [he]
    exact hm.inter (hτ.measurableSet_le t)
  refine (hτ.measurableSet E).mpr ⟨?_, hPiece⟩
  have h : E = ⋃ n : ℕ, E ∩ {p | (τ p : WithTop ℝ≥0) ≤ (n : ℝ≥0)} := by
    ext p
    constructor
    · intro hp
      obtain ⟨n, hn⟩ := exists_nat_ge (τ p)
      exact Set.mem_iUnion.mpr ⟨n, hp, WithTop.coe_le_coe.mpr hn⟩
    · intro hp
      exact ((Set.mem_iUnion.mp hp).choose_spec).1
  rw [h]
  exact MeasurableSet.iUnion fun n => le_iSup F (n : ℝ≥0) _ (hPiece _)

end StoppedMeasurability

variable {μ : Measure Ω} [IsFiniteMeasure μ] {X : ℝ≥0 → Ω → S}
variable (hX : ∀ t, Measurable[F t] (X t)) (g k : S → ℝ)
  (hg : Measurable g) (hk : Measurable k) {C : ℝ}
  (hgC : ∀ i, ‖g i‖ ≤ C) (hkC : ∀ i, ‖k i‖ ≤ C) (d : ℝ≥0)

include hX hg hk hgC hkC in
theorem setIntegral_stopped_of_countable_range
    (hMarkov : ∀ t {A : Set Ω}, MeasurableSet[F t] A →
      (∫ p in A, k (X t p) ∂μ) = ∫ p in A, g (X (t + d) p) ∂μ)
    {τ : Ω → ℝ≥0} (hτ : IsStoppingTime F (fun p => (τ p : WithTop ℝ≥0)))
    (hRange : (Set.range τ).Countable) {A : Set Ω} (hA : MeasurableSet[hτ.measurableSpace] A) :
    (∫ p in A, k (X (τ p) p) ∂μ) = ∫ p in A, g (X (τ p + d) p) ∂μ := by
  let _ := hRange.to_subtype
  let f (p : Ω) := k (X (τ p) p)
  let q (p : Ω) := g (X (τ p + d) p)
  have hY (t : ℝ≥0) : Measurable (X t) := (hX t).mono (F.le t) le_rfl
  have hf : Measurable f := measurable_stoppingTime_comp_of_countable_range hτ hRange
    (fun t => hk.comp (hY t))
  have hq : Measurable q := measurable_stoppingTime_comp_of_countable_range hτ hRange
    (fun t => hg.comp (hY (t + d)))
  have hfi : Integrable f μ := Integrable.of_bound hf.aestronglyMeasurable C
    (ae_of_all _ fun _ => hkC _)
  have hqi : Integrable q μ := Integrable.of_bound hq.aestronglyMeasurable C
    (ae_of_all _ fun _ => hgC _)
  let B (t : Set.range τ) : Set Ω := A ∩ {p | (τ p : WithTop ℝ≥0) = t.val}
  have hB (t : Set.range τ) : MeasurableSet[F t.val] (B t) :=
    (hτ.measurableSet_inter_eq_iff A t.val).mp (hA.inter (hτ.measurableSet_eq' t.val))
  have hBm (t : Set.range τ) : MeasurableSet (B t) := F.le _ _ (hB t)
  have hBd : Pairwise (Disjoint on B) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro p hp hq
    exact hij (Subtype.ext (WithTop.coe_injective (hp.2.symm.trans hq.2)))
  have hU : A = ⋃ t : Set.range τ, B t := by
    ext p
    simp only [B, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq, WithTop.coe_eq_coe]
    exact ⟨fun hp => ⟨⟨τ p, ⟨p, rfl⟩⟩, hp, rfl⟩, fun ⟨_, hp, _⟩ => hp⟩
  change (∫ p in A, f p ∂μ) = ∫ p in A, q p ∂μ
  rw [hU, integral_iUnion hBm hBd hfi.integrableOn, integral_iUnion hBm hBd hqi.integrableOn]
  apply tsum_congr
  intro t
  calc
    _ = ∫ p in B t, k (X t.val p) ∂μ := by
      apply setIntegral_congr_fun (hBm t)
      intro p hp
      simp only [f, WithTop.coe_injective hp.2]
    _ = ∫ p in B t, g (X (t.val + d) p) ∂μ := hMarkov t.val (hB t)
    _ = _ := by
      apply setIntegral_congr_fun (hBm t)
      intro p hp
      simp only [q, WithTop.coe_injective hp.2]

variable [TopologicalSpace S] [DiscreteTopology S]

omit [MeasurableSpace S] in
private theorem eventually_dyadic_right_eq {f : ℝ≥0 → S} (hf : IsRightContinuous f)
    (t d : ℝ≥0) :
    ∀ᶠ m in atTop, f (dyadicCeilTime m t + d) = f (t + d) := by
  have h := tendsto_comp_of_rightContinuous_of_eventually_ge hf
    ((tendsto_dyadicCeilTime t).add_const d)
    (Eventually.of_forall fun m => add_le_add_left (le_dyadicCeilTime m t) d)
  exact
    h.eventually (mem_nhds_discrete.mpr (Set.mem_singleton (f (t + d))))

include hX hg hk hgC hkC in
theorem setIntegral_stopped_of_rightContinuous
    (hRight : ∀ᵐ p ∂μ, IsRightContinuous (fun t => X t p))
    (hMarkov : ∀ t {A : Set Ω}, MeasurableSet[F t] A →
      (∫ p in A, k (X t p) ∂μ) = ∫ p in A, g (X (t + d) p) ∂μ)
    {τ : Ω → ℝ≥0} (hτ : IsStoppingTime F (fun p => (τ p : WithTop ℝ≥0)))
    {A : Set Ω} (hA : MeasurableSet[hτ.measurableSpace] A) :
    (∫ p in A, k (X (τ p) p) ∂μ) = ∫ p in A, g (X (τ p + d) p) ∂μ := by
  let τm (m : ℕ) (p : Ω) := dyadicCeilTime m (τ p)
  have hStop (m : ℕ) : IsStoppingTime F (fun p => (τm m p : WithTop ℝ≥0)) :=
    isStoppingTime_dyadicCeilTime hτ m
  have hRange (m : ℕ) : (Set.range (τm m)).Countable :=
    (countable_range_dyadicCeilTime m).mono (by rintro _ ⟨p, rfl⟩; exact ⟨τ p, rfl⟩)
  have hAm (m : ℕ) : MeasurableSet[(hStop m).measurableSpace] A :=
    hτ.measurableSpace_mono (hStop m)
      (fun p => WithTop.coe_le_coe.mpr (le_dyadicCeilTime m (τ p))) _ hA
  let f (s : Ω → ℝ≥0) (p : Ω) := k (X (s p) p)
  let q (s : Ω → ℝ≥0) (p : Ω) := g (X (s p + d) p)
  have hY (t : ℝ≥0) : Measurable (X t) := (hX t).mono (F.le t) le_rfl
  have hf (m : ℕ) : Measurable (f (τm m)) :=
    measurable_stoppingTime_comp_of_countable_range (hStop m) (hRange m)
      (fun t => hk.comp (hY t))
  have hq (m : ℕ) : Measurable (q (τm m)) :=
    measurable_stoppingTime_comp_of_countable_range (hStop m) (hRange m)
      (fun t => hg.comp (hY (t + d)))
  let ν := μ.restrict A
  have hF : Tendsto (fun m => ∫ p, f (τm m) p ∂ν) atTop (𝓝 (∫ p, f τ p ∂ν)) :=
    tendsto_integral_of_dominated_convergence (fun _ => C)
      (fun m => (hf m).aestronglyMeasurable) (integrable_const _)
      (fun _ => ae_of_all _ fun _ => hkC _) (ae_restrict_of_ae (hRight.mono fun p hp => by
        apply tendsto_const_nhds.congr'
        filter_upwards [eventually_dyadic_right_eq hp (τ p) 0] with m hm
        exact congrArg k (by simpa only [add_zero] using hm.symm)))
  have hQ : Tendsto (fun m => ∫ p, q (τm m) p ∂ν) atTop (𝓝 (∫ p, q τ p ∂ν)) :=
    tendsto_integral_of_dominated_convergence (fun _ => C)
      (fun m => (hq m).aestronglyMeasurable) (integrable_const _)
      (fun _ => ae_of_all _ fun _ => hgC _) (ae_restrict_of_ae (hRight.mono fun p hp => by
        apply tendsto_const_nhds.congr'
        filter_upwards [eventually_dyadic_right_eq hp (τ p) d] with m hm
        exact congrArg g hm.symm))
  have he (m : ℕ) : (∫ p, f (τm m) p ∂ν) = ∫ p, q (τm m) p ∂ν :=
    setIntegral_stopped_of_countable_range hX g k hg hk hgC hkC d hMarkov
      (hStop m) (hRange m) (hAm m)
  exact tendsto_nhds_unique hF (hQ.congr (fun m => (he m).symm))

end Rhone.MarkovChain
