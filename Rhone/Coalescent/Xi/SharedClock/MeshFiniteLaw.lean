/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.Xi.SharedClock.MeshDrivers
public import Rhone.Coalescent.Xi.SharedClock.MeshCompare
public import Rhone.Coalescent.Xi.SharedClock.MeshTraffic

/-! # The independent and tagged graphical paths agree on good mesh words -/

@[expose] public section

noncomputable section

namespace Rhone.Coalescent.ExchangeablePartition

open Finset Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

attribute [local instance] xiPartitionMeasurableSpace xiPartitionDiscreteMeasurableSpace
local instance (n : ℕ) : MeasurableSpace (xiSharedClockPrefix n) := ⊤
local instance (n : ℕ) : DiscreteMeasurableSpace (xiSharedClockPrefix n) := ⟨fun _ => trivial⟩

private theorem measurable_meshReadPrefix {k : ℕ} (n : ℕ) :
    Measurable (xiMeshReadPrefix (k := k) n) := by
  have he : Measurable (xiMeshColourExtend (k := k)) := by
    apply Measurable.of_eval
    intro j
    by_cases h : j < k
    · simpa only [xiMeshColourExtend, dite_eq_left h] using
        measurable_pi_apply (⟨j, h⟩ : Fin k)
    · simpa only [xiMeshColourExtend, dite_eq_right h] using measurable_const
  exact Measurable.of_eval fun j =>
    ((measurable_pi_apply (j.val + 1)).comp (measurable_xiGenerationPrefix n)).comp he

private theorem meas_meshArray (n : ℕ) {k : ℕ} (t : Fin k → ℝ≥0) :
    Measurable (fun u => xiSharedClockMeshArray u n t) := by
  apply Measurable.of_eval
  intro j
  apply Measurable.of_eval
  intro i
  have h (a : Fin k) : Measurable (fun u : XiSharedClockInput =>
      poissonClockRightContinuous (u.1 i) (t a)) :=
    ((measurable_pi_apply (t a)).comp measurable_poissonClockRightContinuous).comp
      ((measurable_pi_apply (i : XiSharedClockIndex)).comp measurable_fst)
  exact (measurable_of_countable (fun q : Fin k → ℕ => poissonCountDelta q j)).comp
    (Measurable.of_eval h)

private theorem meas_meshTickCounts {k : ℕ} (t : Fin k → ℝ≥0) :
    Measurable (fun z : ℝ≥0 → ℕ => poissonCountDelta
      (fun j => poissonClockRightContinuous z (t j))) :=
  (measurable_of_countable (poissonCountDelta (k := k))).comp
    (Measurable.of_eval fun j =>
      (measurable_pi_apply (t j)).comp measurable_poissonClockRightContinuous)

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
theorem xiSharedGraphical_mesh_compare (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ]
    (κ : ℝ≥0) (hκ : 0 < κ) (n : ℕ)
    (h₀ : xiEventIntensityMeasure Ξ Set.univ ≠ 0) (hfin : xiEventIntensityMeasure Ξ Set.univ ≠ ∞)
    {p₀ : RankedMass} (hzero : paintboxCollisionMass p₀ = 0)
    {k : ℕ} (t : Fin k → ℝ≥0) (ht : Monotone t) (A : Set (Fin k → XiPrefixState n)) :
    |((xiSharedGraphicalClockInputLaw Ξ κ).map
        (fun u j => xiSharedGraphicalPrefix u n (t j))).real A -
      ((xiSharedTaggedDriver Ξ κ n).map (fun u j =>
        xiGenerationPrefix n (fun l => xiRenderVisibleClock (u.2 l))
          (poissonClockRightContinuous u.1 (t j)))).real A| ≤
      (xiHybridRate Ξ κ n : ℝ) ^ 2 * ∑ j, (xiPoissonObservationIntervals t ht j : ℝ) ^ 2 := by
  classical
  let I := xiSharedClockPrefix n
  let r (i : I) := xiSharedClockRate Ξ κ i
  let dt := xiPoissonObservationIntervals t ht
  let R := xiHybridRate Ξ κ n
  let τ := finiteRateTagLaw r
  let ρ := xiGenerationColourLaw Ξ (xiPaintboxEventRate Ξ)⁻¹
  let P := xiSharedGraphicalClockInputLaw Ξ κ
  let Q := xiSharedTaggedDriver Ξ κ n
  have hR : ∑ i, r i = R := xiSharedClockPrefix_rate_sum Ξ κ n hfin
  have hpos : 0 < R := xiHybridRate_pos Ξ κ n h₀ hfin
  let _ : IsProbabilityMeasure P := xiSharedGraphicalClockInputLaw_probability Ξ κ h₀ hfin
  let _ : IsProbabilityMeasure Q := xiSharedTaggedDriver_probability Ξ κ n h₀ hfin
  let _ : IsProbabilityMeasure τ := finiteRateTagLaw_probability r (hR.symm ▸ hpos)
  let _ : IsProbabilityMeasure ρ := xiGenerationColourLaw_isProbabilityMeasure Ξ _
    (xiPaintboxEventRate_inv_mul_intensity Ξ h₀ hfin).le
  let Z := Measure.infinitePi (fun _ : ℕ => ρ)
  let W := Measure.infinitePi (fun _ : ℕ => τ.prod ρ)
  let α := (Measure.pi (fun j => Measure.pi (fun i => poissonMeasure (r i * dt j)))).prod Z
  let β := (Measure.pi (fun j => poissonMeasure (R * dt j))).prod W
  let f (u : XiSharedClockInput) (j : Fin k) := xiSharedGraphicalPrefix u n (t j)
  let g (u : XiSharedTaggedInput n) (j : Fin k) :=
    xiGenerationPrefix n (fun l => xiRenderVisibleClock (u.2 l))
      (poissonClockRightContinuous u.1 (t j))
  have hf : Measurable f := Measurable.of_eval fun j => measurable_xiSharedGraphicalPrefix n (t j)
  have hg : Measurable g := Measurable.of_eval fun j =>
    (xiSharedTaggedDriver_hasFDD Ξ κ n h₀ hfin hzero).measurable (t j)
  let c (z : ℝ≥0 → ℕ) := poissonCountDelta (fun j => poissonClockRightContinuous z (t j))
  let loadL (u : XiSharedClockInput) := (xiSharedClockMeshArray u n t, u.2)
  let loadR (u : XiSharedTaggedInput n) := (c u.1, u.2)
  have hLm : Measurable loadL := (meas_meshArray n t).prodMk measurable_snd
  have hRm : Measurable loadR := ((meas_meshTickCounts t).comp measurable_fst).prodMk measurable_snd
  have hloadL : P.map loadL = α := xiSharedClockMeshArray_map_colours Ξ κ hκ h₀ hfin n t ht
  have hloadR : Q.map loadR = β := by
    change ((poissonCommonClockLaw R).prod W).map (Prod.map c id) = _
    rw [← Measure.map_prod_map _ _ (meas_meshTickCounts t) measurable_id, Measure.map_id,
      show (poissonCommonClockLaw R).map c = _ from
        poissonCommonClockLaw_map_increments R hpos t ht,
      Measure.infinitePi_eq_pi]
  let tags (u : (Fin k → ℕ) × (ℕ → I × (ℕ → ℕ))) := (u.1, fun j => (u.2 j).1)
  have htags : Measurable tags := measurable_fst.prodMk (Measurable.of_eval fun j =>
    measurable_fst.comp ((measurable_pi_apply j).comp measurable_snd))
  let L' (w : Fin k → Option I) : Set ((Fin k → I → ℕ) × (ℕ → ℕ → ℕ)) :=
    {poissonGoodWordCounts w} ×ˢ Set.univ
  let R' (w : Fin k → Option I) :=
    {poissonGoodWordTickCounts w} ×ˢ {z : ℕ → I × (ℕ → ℕ) |
      ∀ j : {j // (w j).isSome}, (z (poissonGoodWordTickIndex w j)).1 = (w j).get j.property}
  have hR' (w : Fin k → Option I) :
      R' w = (poissonMergedGoodWord ∘ tags) ⁻¹' {some w} := by
    rw [Set.preimage_comp, poissonMergedGoodWord_preimage]
    ext z
    simp only [R', tags, Set.mem_preimage, Set.mem_prod, poissonGoodWordTagEvent,
      Set.mem_ofPred_eq]
    constructor <;> rintro ⟨hc, ht'⟩
    · exact ⟨hc, funext ht'⟩
    · exact ⟨hc, fun j => congrFun ht' j⟩
  have hL'm (w : Fin k → Option I) : MeasurableSet (L' w) :=
    (measurableSet_singleton _).prod MeasurableSet.univ
  have hR'm (w : Fin k → Option I) : MeasurableSet (R' w) := by
    let : MeasurableSpace (Option (Fin k → Option I)) := ⊤
    rw [hR']
    exact (measurable_poissonMergedGoodWord.comp htags) MeasurableSet.of_discrete
  let L (w : Fin k → Option I) := loadL ⁻¹' L' w
  let V (w : Fin k → Option I) := loadR ⁻¹' R' w
  have hLvis (w : Fin k → Option I) : MeasurableSet (L w) := hLm (hL'm w)
  have hRvis (w : Fin k → Option I) : MeasurableSet (V w) := hRm (hR'm w)
  have hLdis : Pairwise fun i j => Disjoint (L i) (L j) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro u hui huj
    have ha : xiSharedClockMeshArray u n t = poissonGoodWordCounts i := hui.1
    have hb : xiSharedClockMeshArray u n t = poissonGoodWordCounts j := huj.1
    exact hij (poissonGoodWordCounts_injective (ha.symm.trans hb))
  have hRdis : Pairwise fun i j => Disjoint (V i) (V j) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro z hz hz'
    have hi : loadR z ∈ R' i := hz
    have hj : loadR z ∈ R' j := hz'
    rw [hR'] at hi hj
    exact hij (Option.some.inj ((Set.mem_singleton_iff.mp hi).symm.trans
      (Set.mem_singleton_iff.mp hj)))
  have hgood (w : Fin k → Option I) :
      (P.restrict (L w)).map f = (Q.restrict (V w)).map g := by
    let U := {i // xiMeshWordSources w i = some none}
    let e (j : U) := xiPaintRowsBefore (xiMeshWordSources w) j
    let s : U → {j // (w j).isSome} := xiMeshPaintingCellToActive w
    let ψ (z : U → ℕ → ℕ) := xiMeshReadPrefix n (xiMeshColourWord (xiMeshWordSources w) z)
    have hψ : Measurable ψ := (measurable_meshReadPrefix n).comp (measurable_xiMeshColourWord _)
    let F (u : (Fin k → I → ℕ) × (ℕ → ℕ → ℕ)) (j : U) := u.2 (e j)
    let G (u : (Fin k → ℕ) × (ℕ → I × (ℕ → ℕ))) (j : U) :=
      (u.2 (poissonGoodWordTickIndex w (s j))).2
    have hF : Measurable F := Measurable.of_eval fun j =>
      (measurable_pi_apply (e j)).comp measurable_snd
    have hG : Measurable G := Measurable.of_eval fun j =>
      measurable_snd.comp ((measurable_pi_apply _).comp measurable_snd)
    have hm := poissonGoodWord_map_selected_colours w r dt τ ρ (hR.symm ▸ hpos)
      (finiteRateTagLaw_real_singleton r) e (xiPaintRowsBefore_injective _) s
      (xiMeshPaintingCellToActive_injective w)
    have hcomp : (α.restrict (L' w)).map F = (β.restrict (R' w)).map G := by
      simpa only [hR] using hm
    have heL : f =ᵐ[P.restrict (L w)] (ψ ∘ F) ∘ loadL := by
      filter_upwards [ae_restrict_mem (hLvis w),
        ae_restrict_of_ae (xiSharedGraphicalClockInputLaw_ae_start_zero Ξ κ hκ h₀ hfin)]
        with u hu hzero'
      funext j
      exact xiSharedGraphicalPrefix_mesh_word u n t ht w hu.1 (fun i _ => hzero' i) j
    have heR : g =ᵐ[Q.restrict (V w)] (ψ ∘ G) ∘ loadR := by
      filter_upwards [ae_restrict_mem (hRvis w)] with u hu
      funext j
      exact xiMergedGraphicalPrefix_mesh_word w
        (fun l => poissonClockRightContinuous u.1 (t l))
        ((poissonClockRightContinuous_mono u.1).comp ht) u.2 hu.1 hu.2 j
    rw [Measure.map_congr heL, Measure.map_congr heR,
      ← Measure.map_map (hψ.comp hF) hLm, ← Measure.map_map (hψ.comp hG) hRm,
      ← Measure.restrict_map hLm (hL'm w), ← Measure.restrict_map hRm (hR'm w),
      hloadL, hloadR, ← Measure.map_map hψ hF, ← Measure.map_map hψ hG, hcomp]
  have hbound := abs_map_real_sub_le_of_matching_good_restrictions P Q hf hg L V
    hLvis hRvis hLdis hRdis hgood (MeasurableSet.of_discrete (s := A))
  have hbadL : (⋃ w, L w)ᶜ =
      {u | ∃ j : Fin k, 2 ≤ ∑ i : I, xiSharedClockMeshArray u n t j i} := by
    ext u
    simp only [Set.mem_compl_iff, Set.mem_iUnion, Set.mem_ofPred_eq]
    have h : (∃ w, u ∈ L w) ↔ ∃ w, poissonGoodWordCounts w = xiSharedClockMeshArray u n t :=
      ⟨fun ⟨w, hw⟩ => ⟨w, hw.1.symm⟩, fun ⟨w, hw⟩ => ⟨w, hw.symm, Set.mem_univ _⟩⟩
    rw [h, exists_poissonGoodWordCounts_iff]
    push Not
    rfl
  have hbadR : (⋃ w, V w)ᶜ = {u | ∃ j : Fin k, 2 ≤ c u.1 j} := by
    ext u
    simp only [Set.mem_compl_iff, Set.mem_iUnion, Set.mem_ofPred_eq]
    have h : (∃ w, u ∈ V w) ↔ ∃ w, (c u.1, fun j => (u.2 j).1) ∈
        ({poissonGoodWordTickCounts w} ×ˢ poissonGoodWordTagEvent w) := by
      constructor <;> rintro ⟨w, hw⟩
      · exact ⟨w, hw.1, funext hw.2⟩
      · exact ⟨w, hw.1, fun j => congrFun hw.2 j⟩
    rw [h, exists_poissonMergedGoodWord_iff]
    push Not
    constructor <;> rintro ⟨j, hj⟩ <;> exact ⟨j, by omega⟩
  rw [hbadL, hbadR] at hbound
  have hcL := xiSharedGraphicalClockInputLaw_multiEventMesh_bound Ξ κ hκ h₀ hfin t ht I
  have hcR := poissonCommonClockLaw_multiEventMesh_bound R hpos t ht
  have hRlaw : Q.map Prod.fst = poissonCommonClockLaw R := by
    change ((poissonCommonClockLaw R).prod W).map Prod.fst = _
    rw [Measure.map_fst_prod, measure_univ, one_smul]
  let N : Set (ℝ≥0 → ℕ) := {z | ∃ j : Fin k, 2 ≤ c z j}
  have hNm : MeasurableSet N :=
    meas_meshTickCounts t (MeasurableSet.of_discrete
      (s := {v : Fin k → ℕ | ∃ j, 2 ≤ v j}))
  have hRreal : Q.real {u : XiSharedTaggedInput n | ∃ j : Fin k, 2 ≤ c u.1 j} =
      (poissonCommonClockLaw R).real N := by
    change Q.real (Prod.fst ⁻¹' N) = _
    rw [← map_measureReal_apply measurable_fst hNm, hRlaw]
  rw [hRreal] at hbound
  have hcL' : P.real {u | ∃ j : Fin k, 2 ≤ ∑ i : I, xiSharedClockMeshArray u n t j i} ≤
      (R : ℝ) ^ 2 * (∑ j, (dt j : ℝ) ^ 2) / 2 := by
    have hRc : (∑ i : I, (xiSharedClockRate Ξ κ i : ℝ)) = (R : ℝ) := by
      rw [← NNReal.coe_sum]
      exact congrArg NNReal.toReal hR
    rw [hRc] at hcL
    exact hcL
  have hcR' : (poissonCommonClockLaw R).real N ≤
      (R : ℝ) ^ 2 * (∑ j, (dt j : ℝ) ^ 2) / 2 := hcR
  exact hbound.trans ((add_le_add hcL' hcR').trans_eq (by ring))

end Rhone.Coalescent.ExchangeablePartition
