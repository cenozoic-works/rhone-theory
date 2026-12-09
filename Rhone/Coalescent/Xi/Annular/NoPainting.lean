/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.Xi.Annular.Measurable
public import Rhone.Coalescent.Xi.Annular.ZeroClock

/-! # Removing all painting marks and controlling the error on a finite prefix -/

@[expose] public section

noncomputable section

namespace Rhone.Coalescent.ExchangeablePartition

open Finset MeasureTheory Set
open scoped NNReal ENNReal

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
def xiAnnularDropPainting (u : XiAnnularGraphicalInput) : XiAnnularGraphicalInput :=
  (fun _ => (fun _ => 0, fun _ _ => 0), u.2)

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
theorem measurable_xiAnnularDropPainting : Measurable xiAnnularDropPainting :=
  measurable_const.prodMk measurable_snd

private theorem subset_xiPaintingAnnulus_positive (m : ℕ) :
    xiPaintingAnnulus m ⊆ {p | 0 < paintboxCollisionMass p} := by
  rw [← iUnion_xiPaintingAnnulus]
  exact subset_iUnion xiPaintingAnnulus m

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
theorem xiAnnularDropPainting_map (Ξ Ψ : Measure RankedMass) [IsFiniteMeasure Ξ]
    [IsFiniteMeasure Ψ] (κ : ℝ≥0) (hΞ : Ξ {p | 0 < paintboxCollisionMass p} = 0) :
    (xiAnnularGraphicalInputLaw Ψ κ).map xiAnnularDropPainting =
      xiAnnularGraphicalInputLaw Ξ κ := by
  have ha (m : ℕ) : xiAnnularPainting Ξ m = 0 := by
    apply Measure.restrict_eq_zero.mpr
    exact bot_unique ((measure_mono (subset_xiPaintingAnnulus_positive m)).trans_eq hΞ)
  have hz : xiEventIntensityMeasure (0 : Measure RankedMass) = 0 := by
    simp [xiEventIntensityMeasure]
  have hclock (m : ℕ) : xiAnnularClockLaw Ξ m = Measure.dirac (fun _ => 0, fun _ _ => 0) := by
    simp [xiAnnularClockLaw, xiPaintboxEventRate, ha, hz]
  let B := Measure.infinitePi (fun _ : ℕ × ℕ =>
    if κ = 0 then Measure.dirac (fun _ => 0) else poissonCommonClockLaw κ)
  let a : ℕ → XiAnnularClockInput := fun _ => (fun _ => 0, fun _ _ => 0)
  let _ : IsProbabilityMeasure (xiIndependentAnnularClockLaw Ψ) := by
    unfold xiIndependentAnnularClockLaw
    infer_instance
  change ((xiIndependentAnnularClockLaw Ψ).prod B).map
    (Prod.map (fun _ => a) id) = (xiIndependentAnnularClockLaw Ξ).prod B
  rw [← Measure.map_prod_map _ _ measurable_const measurable_id, Measure.map_id,
    Measure.map_const, measure_univ, one_smul]
  have he : xiIndependentAnnularClockLaw Ξ = Measure.dirac a := by
    change Measure.infinitePi (xiAnnularClockLaw Ξ) = _
    rw [show xiAnnularClockLaw Ξ = fun m => Measure.dirac (a m) from funext hclock,
      Measure.infinitePi_dirac]
  rw [he]

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
theorem xiAnnularGraphicalPrefix_dropPainting_eq (u : XiAnnularGraphicalInput) (n : ℕ)
    (t : ℝ≥0) (h : xiAnnularEffectiveMarkIds u.1 n t = ∅) :
    xiAnnularGraphicalPrefix (xiAnnularDropPainting u) n t = xiAnnularGraphicalPrefix u n t := by
  classical
  have hdrop : xiAnnularEffectiveMarkIds (xiAnnularDropPainting u).1 n t = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro e he
    have hk := he.1
    change e.2 < poissonClockRightContinuous (fun _ => 0) t at hk
    rw [poissonClockRightContinuous_zero] at hk
    exact Nat.not_lt_zero _ hk
  have hf : (xiAnnularEffectiveMarkIds u.1 n t).Finite := h.symm ▸ Set.finite_empty
  have hfd : (xiAnnularEffectiveMarkIds (xiAnnularDropPainting u).1 n t).Finite :=
    hdrop.symm ▸ Set.finite_empty
  have hEq : hf.toFinset = hfd.toFinset := by
    ext e
    simp only [Set.Finite.mem_toFinset, hdrop, h]
  rw [xiAnnularGraphicalPrefix, dite_eq_left hfd, xiAnnularGraphicalPrefix, dite_eq_left hf, hEq]
  have hA : xiAnnularBinaryInput (xiAnnularDropPainting u) = xiAnnularBinaryInput u := rfl
  have hC (e : XiAnnularGraphicalEvent)
      (he : e ∈ xiAnnularGraphicalEvents u n t hfd.toFinset) :
      xiAnnularGraphicalColour (xiAnnularDropPainting u) e = xiAnnularGraphicalColour u e := by
    cases e with
    | inl e =>
      simp only [xiAnnularGraphicalEvents, Finset.inl_mem_disjSum,
        Set.Finite.mem_toFinset, hdrop, Set.mem_empty_iff_false] at he
    | inr e => exact congrArg (fun b : XiSharedClockInput => xiSharedEventColour b.2 e) hA
  have hS : xiAnnularGraphicalEvents (xiAnnularDropPainting u) n t hfd.toFinset =
      xiAnnularGraphicalEvents u n t hfd.toFinset := by simp only [xiAnnularGraphicalEvents, hA]
  let S := xiAnnularGraphicalEvents u n t hfd.toFinset
  have horder {a b : XiAnnularGraphicalEvent} (ha : a ∈ S) (hb : b ∈ S) :
      xiAnnularGraphicalEventLE (xiAnnularDropPainting u) a b ↔
        xiAnnularGraphicalEventLE u a b := by
    have hr (e : XiAnnularGraphicalEvent) (he : e ∈ S) :
        xiAnnularGraphicalArrival (xiAnnularDropPainting u) e = xiAnnularGraphicalArrival u e := by
      cases e with
      | inl e =>
        change Sum.inl e ∈ xiAnnularGraphicalEvents u n t hfd.toFinset at he
        simp only [xiAnnularGraphicalEvents, Finset.inl_mem_disjSum,
          Set.Finite.mem_toFinset, hdrop, Set.mem_empty_iff_false] at he
      | inr e => exact congrArg (fun b : XiSharedClockInput => xiSharedArrival b e) hA
    unfold xiAnnularGraphicalEventLE
    rw [hr a ha, hr b hb]
  have hs : S.sort (xiAnnularGraphicalEventLE (xiAnnularDropPainting u)) =
      S.sort (xiAnnularGraphicalEventLE u) := by
    let l := S.sort (xiAnnularGraphicalEventLE u)
    have hp := S.pairwise_sort (xiAnnularGraphicalEventLE u)
    have hn := S.sort_nodup (xiAnnularGraphicalEventLE u)
    have he : l.toFinset = S := Finset.sort_toFinset _ _
    change S.sort (xiAnnularGraphicalEventLE (xiAnnularDropPainting u)) = l
    rw [← he]
    apply (List.toFinset_sort _ hn).mpr
    exact hp.imp_of_mem fun {_a _b} ha hb hh => (horder
      ((Finset.mem_sort _).mp ha) ((Finset.mem_sort _).mp hb)).mpr hh
  unfold xiAnnularGraphicalReadPrefix
  rw [hS]
  change (S.sort _).foldl _ _ = (S.sort _).foldl _ _
  rw [hs]
  have hfold (l : List XiAnnularGraphicalEvent) (π : XiPrefixState n)
      (hm : ∀ x ∈ l, x ∈ S) :
      l.foldl (fun q e => xiLeastCoagulate q (xiAnnularGraphicalColour (xiAnnularDropPainting u) e))
        π = l.foldl (fun q e => xiLeastCoagulate q (xiAnnularGraphicalColour u e)) π := by
    induction l generalizing π with
    | nil => rfl
    | cons e l ih =>
      rw [List.foldl_cons, List.foldl_cons, hC e (hm e List.mem_cons_self)]
      exact ih _ (fun x hx => hm x (List.mem_cons_of_mem e hx))
  exact hfold _ _ (fun x hx => (Finset.mem_sort _).mp hx)

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
theorem xiAnnularGraphicalInputLaw_any_effective_le (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ]
    (κ : ℝ≥0) (n : ℕ) (T : ℝ≥0) :
    xiAnnularGraphicalInputLaw Ξ κ {u | xiAnnularEffectiveMarkIds u.1 n T ≠ ∅} ≤
      ((n.choose 2 : ℝ≥0∞) * (T : ℝ≥0∞)) * Ξ {p | 0 < paintboxCollisionMass p} := by
  let P := xiAnnularGraphicalInputLaw Ξ κ
  let f (m : ℕ) (u : XiAnnularGraphicalInput) := u.1 m
  let A (m : ℕ) := f m ⁻¹' xiAnnularEffectiveArrival n T
  have he : {u : XiAnnularGraphicalInput | xiAnnularEffectiveMarkIds u.1 n T ≠ ∅} =
      ⋃ m, A m := by
    ext u
    rw [Set.mem_iUnion]
    change xiAnnularEffectiveMarkIds u.1 n T ≠ ∅ ↔ _
    rw [← Set.nonempty_iff_ne_empty]
    constructor
    · rintro ⟨⟨m, l⟩, h⟩
      exact ⟨m, l, h.1, h.2⟩
    · rintro ⟨m, l, hl, h⟩
      exact ⟨(m, l), hl, h⟩
  rw [he]
  refine (measure_iUnion_le A).trans ?_
  have hl (m) : P (A m) ≤
      ((n.choose 2 : ℝ≥0∞) * (T : ℝ≥0∞)) * Ξ (xiPaintingAnnulus m) := by
    have hf (m) : Measurable (f m) := (measurable_pi_apply m).comp measurable_fst
    have hm : MeasurableSet (xiAnnularEffectiveArrival n T) := by
      have hs : xiAnnularEffectiveArrival n T =
          ⋃ l : ℕ, {u | l < poissonClockRightContinuous u.1 T} ∩
            (fun u : XiAnnularClockInput => u.2 l) ⁻¹' xiEffectivePaintMark n := by
        ext u
        simp [xiAnnularEffectiveArrival]
      rw [hs]
      exact MeasurableSet.iUnion fun i => (measurableSet_lt measurable_const
        (((measurable_pi_apply T).comp measurable_poissonClockRightContinuous).comp
          measurable_fst)).inter (((measurable_pi_apply i).comp measurable_snd)
            (measurableSet_xiEffectivePaintMark n))
    change P ((f m) ⁻¹' xiAnnularEffectiveArrival n T) ≤ _
    rw [← Measure.map_apply (hf m) hm]
    have hP : P.map Prod.fst = xiIndependentAnnularClockLaw Ξ := by
      unfold P xiAnnularGraphicalInputLaw
      rw [Measure.map_fst_prod, measure_univ, one_smul]
    have hp : P.map (f m) = xiAnnularClockLaw Ξ m := by
      change P.map ((fun v : ℕ → XiAnnularClockInput => v m) ∘ Prod.fst) = _
      rw [← Measure.map_map (measurable_pi_apply m) measurable_fst, hP]
      exact Measure.infinitePi_map_eval _ m
    rw [hp]
    exact xiAnnularClockLaw_effectiveArrival_le Ξ m n T
  exact (ENNReal.tsum_le_tsum hl).trans_eq (by
    rw [ENNReal.tsum_mul_left, tsum_xiPaintingAnnulus_mass])

end Rhone.Coalescent.ExchangeablePartition
