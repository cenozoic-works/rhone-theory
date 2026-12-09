/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.Xi.Annular.CellEvents
public import Rhone.Coalescent.Xi.Annular.TaggedRendering
public import Rhone.Coalescent.Xi.Annular.GoodMarks
public import Rhone.Coalescent.Xi.Annular.Measurable
public import Rhone.Coalescent.Xi.SharedClock.MeshCompare
public import Rhone.Coalescent.Xi.SharedClock.MeshTraffic

/-! # Finite-mesh comparison of independent annular and merged graphical paths -/

@[expose] public section

noncomputable section

namespace Rhone.Coalescent.ExchangeablePartition

open Finset Filter MeasureTheory ProbabilityTheory Rhone.Probability Set
open scoped NNReal ENNReal

attribute [local instance] xiPartitionMeasurableSpace xiPartitionDiscreteMeasurableSpace
local instance (M n : ℕ) : MeasurableSpace (XiAnnularMeshSource M n) := ⊤
local instance (M n : ℕ) : DiscreteMeasurableSpace (XiAnnularMeshSource M n) := ⟨fun _ => trivial⟩

private theorem measurable_annularMeshRead {I : Type*} {k : ℕ} (n : ℕ)
    (w : Fin k → Option I) :
    Measurable (fun z => xiMeshReadPrefix n (xiAnnularMeshColourWord w z)) := by
  have he : Measurable (xiMeshColourExtend (k := k)) := by
    apply Measurable.of_eval
    intro j
    by_cases h : j < k
    · simpa only [xiMeshColourExtend, dite_eq_left h] using
        measurable_pi_apply (⟨j, h⟩ : Fin k)
    · simpa only [xiMeshColourExtend, dite_eq_right h] using measurable_const
  have hv : Measurable (xiAnnularMeshColourWord w) := by
    apply Measurable.of_eval
    intro j
    by_cases h : (w j).isSome
    · simpa only [xiAnnularMeshColourWord, dite_eq_left h] using
        measurable_pi_apply (⟨j, h⟩ : {a // (w a).isSome})
    · simpa only [xiAnnularMeshColourWord, dite_eq_right h] using measurable_const
  exact Measurable.of_eval fun j =>
    ((measurable_pi_apply (j.val + 1)).comp (measurable_xiGenerationPrefix n)).comp (he.comp hv)

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
theorem xiAnnularGraphical_mesh_compare (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ]
    (m n : ℕ)
    (h₀ : xiEventIntensityMeasure (xiRetainedPaintbox Ξ (xiPaintingThreshold m)) univ ≠ 0)
    {p₀ : RankedMass} (hzero : paintboxCollisionMass p₀ = 0)
    {k : ℕ} (t : Fin k → ℝ≥0) (ht : Monotone t) (A : Set (Fin k → XiPrefixState n)) :
    |((xiAnnularGraphicalInputLaw Ξ (xiKingmanRate Ξ)).map
        (fun u j => xiTruncatedAnnularGraphicalPrefix u n (m + 1) (t j))).real A -
      ((xiAnnularMergedDriver Ξ (xiKingmanRate Ξ) m n).map (fun u j =>
        xiGenerationPrefix n (fun l => xiAnnularTaggedRender (u.2 l))
          (poissonClockRightContinuous u.1 (t j)))).real A| ≤
      (xiHybridRate (xiRetainedPaintbox Ξ (xiPaintingThreshold m)) (xiKingmanRate Ξ) n : ℝ) ^ 2 *
        ∑ j, (xiPoissonObservationIntervals t ht j : ℝ) ^ 2 := by
  classical
  let κ := xiKingmanRate Ξ
  let I := XiAnnularMeshSource (m + 1) n
  let r : I → ℝ≥0 := xiAnnularMeshSourceRate Ξ κ
  let dt := xiPoissonObservationIntervals t ht
  let R : ℝ≥0 := ∑ i, r i
  let τ := finiteRateTagLaw r
  let ρ : I → Measure (ℕ → ℕ) := xiAnnularMeshSourceColourLaw Ξ
  let P := xiAnnularGraphicalInputLaw Ξ κ
  let Q := xiAnnularMergedDriver Ξ κ m n
  have hR : R = xiHybridRate (xiRetainedPaintbox Ξ (xiPaintingThreshold m)) κ n :=
    xiAnnularMeshSourceRate_sum Ξ κ m n
  have hpos : 0 < R := hR.symm ▸ xiHybridRate_pos _ κ n h₀
    (xiRetainedPaintbox_eventIntensity_ne_top Ξ (xiPaintingThreshold_pos m))
  let _ : IsProbabilityMeasure τ := finiteRateTagLaw_probability r hpos
  let _ : IsProbabilityMeasure Q := xiAnnularMergedDriver_probability Ξ κ m n h₀
  let Z := Measure.infinitePi (fun i => Measure.infinitePi (fun _ : ℕ => ρ i))
  let W := Measure.infinitePi (fun _ : ℕ => τ.prod (Measure.infinitePi ρ))
  let α := (Measure.pi (fun j => Measure.pi (fun i => poissonMeasure (r i * dt j)))).prod Z
  let β := (Measure.pi (fun j => poissonMeasure (R * dt j))).prod W
  let f (u : XiAnnularGraphicalInput) (j : Fin k) :=
    xiTruncatedAnnularGraphicalPrefix u n (m + 1) (t j)
  let g (u : XiAnnularTaggedInput (m + 1) n) (j : Fin k) :=
    xiGenerationPrefix n (fun l => xiAnnularTaggedRender (u.2 l))
      (poissonClockRightContinuous u.1 (t j))
  have hf : Measurable f := Measurable.of_eval fun j =>
    measurable_xiTruncatedAnnularGraphicalPrefix n (m + 1) (t j)
  have hg : Measurable g := Measurable.of_eval fun j =>
    (xiAnnularMergedDriver_hasFDD Ξ m n h₀ hzero).measurable (t j)
  let c (z : ℝ≥0 → ℕ) := poissonCountDelta (fun j => poissonClockRightContinuous z (t j))
  have hc : Measurable c :=
    (measurable_of_countable (poissonCountDelta (k := k))).comp
      (Measurable.of_eval fun j => (measurable_pi_apply (t j)).comp
        measurable_poissonClockRightContinuous)
  let loadL (u : XiAnnularGraphicalInput) : (Fin k → I → ℕ) × (I → ℕ → ℕ → ℕ) :=
    (xiAnnularMeshArray u t, fun i : I => (xiAnnularMeshSourceInput u i).2)
  let loadR (u : XiAnnularTaggedInput (m + 1) n) := (c u.1, u.2)
  have hS : Measurable (xiAnnularMeshSourceInput (M := m + 1) (n := n)) := by
    apply Measurable.of_eval
    intro i
    cases i
    · exact (measurable_pi_apply _).comp measurable_fst
    · exact ((measurable_pi_apply _).comp measurable_snd).prodMk measurable_const
  have hLm : Measurable loadL := by
    apply Measurable.prodMk ?_ (Measurable.of_eval fun i =>
      measurable_snd.comp ((measurable_pi_apply i).comp hS))
    apply Measurable.of_eval
    intro j
    exact Measurable.of_eval fun i => (measurable_pi_apply j).comp
      (hc.comp (measurable_fst.comp ((measurable_pi_apply i).comp hS)))
  have hRm : Measurable loadR := (hc.comp measurable_fst).prodMk measurable_snd
  have hloadL : P.map loadL = α := xiAnnularMeshArray_map_colours Ξ κ (m + 1) n t ht
  have hloadR : Q.map loadR = β := by
    change ((poissonCommonClockLaw R).prod W).map (Prod.map c id) = _
    rw [← Measure.map_prod_map _ _ hc measurable_id, Measure.map_id,
      show (poissonCommonClockLaw R).map c = _ from
        poissonCommonClockLaw_map_increments R hpos t ht, Measure.infinitePi_eq_pi]
  let tags (u : (Fin k → ℕ) × (ℕ → I × (I → ℕ → ℕ))) := (u.1, fun j => (u.2 j).1)
  have htags : Measurable tags := measurable_fst.prodMk (Measurable.of_eval fun j =>
    measurable_fst.comp ((measurable_pi_apply j).comp measurable_snd))
  let L' (w : Fin k → Option I) : Set ((Fin k → I → ℕ) × (I → ℕ → ℕ → ℕ)) :=
    {poissonGoodWordCounts w} ×ˢ Set.univ
  let R' (w : Fin k → Option I) :=
    {poissonGoodWordTickCounts w} ×ˢ {z : ℕ → I × (I → ℕ → ℕ) |
      ∀ j : {j // (w j).isSome}, (z (poissonGoodWordTickIndex w j)).1 = (w j).get j.property}
  have hR' (w : Fin k → Option I) :
      R' w = (poissonMergedGoodWord ∘ tags) ⁻¹' {some w} := by
    rw [Set.preimage_comp, poissonMergedGoodWord_preimage]
    ext z
    simp only [R', tags, Set.mem_preimage, Set.mem_prod, poissonGoodWordTagEvent, Set.mem_ofPred_eq]
    constructor <;> rintro ⟨ha, hb⟩
    · exact ⟨ha, funext hb⟩
    · exact ⟨ha, fun j => congrFun hb j⟩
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
    have ha : xiAnnularMeshArray u t = poissonGoodWordCounts i := hui.1
    have hb : xiAnnularMeshArray u t = poissonGoodWordCounts j := huj.1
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
    let U := {j // (w j).isSome}
    let ψ (z : U → ℕ → ℕ) := xiMeshReadPrefix n (xiAnnularMeshColourWord w z)
    have hψ : Measurable ψ := measurable_annularMeshRead n w
    let F (u : (Fin k → I → ℕ) × (I → ℕ → ℕ → ℕ)) (j : U) :=
      u.2 (poissonGoodWordSourceIndex w j).1 (poissonGoodWordSourceIndex w j).2
    let G (u : (Fin k → ℕ) × (ℕ → I × (I → ℕ → ℕ))) (j : U) :=
      (u.2 (poissonGoodWordTickIndex w j)).2 ((w j).get j.property)
    have hF : Measurable F := Measurable.of_eval fun j =>
      (measurable_pi_apply (poissonGoodWordSourceIndex w j).2).comp
        ((measurable_pi_apply (poissonGoodWordSourceIndex w j).1).comp measurable_snd)
    have hG : Measurable G := Measurable.of_eval fun j =>
      (measurable_pi_apply ((w j).get j.property)).comp
        (measurable_snd.comp ((measurable_pi_apply _).comp measurable_snd))
    have hcomp : (α.restrict (L' w)).map F = (β.restrict (R' w)).map G :=
      poissonGoodWord_map_selected_sourceSpecific_colours w r dt τ ρ hpos
        (finiteRateTagLaw_real_singleton r)
    have heL : f =ᵐ[P.restrict (L w)] (ψ ∘ F) ∘ loadL := by
      filter_upwards [ae_restrict_mem (hLvis w),
        ae_restrict_of_ae (xiAnnularMeshSource_ae_start_zero Ξ κ (m + 1) n)]
        with u hu hzero'
      funext j
      exact xiTruncatedAnnularGraphicalPrefix_mesh_word u t ht w hu.1 hzero' j
    have heR : g =ᵐ[Q.restrict (V w)] (ψ ∘ G) ∘ loadR := by
      filter_upwards [ae_restrict_mem (hRvis w)] with u hu
      funext j
      have he := xiPoissonMergedPrefix_mesh_word n w
        (fun l => poissonClockRightContinuous u.1 (t l))
        ((poissonClockRightContinuous_mono u.1).comp ht)
        (fun l => xiAnnularTaggedRender (u.2 l)) hu.1 j
      refine he.trans ?_
      congr 2
      funext i
      change (u.2 (poissonGoodWordTickIndex w i)).2
          (u.2 (poissonGoodWordTickIndex w i)).1 =
        (u.2 (poissonGoodWordTickIndex w i)).2 ((w i).get i.property)
      rw [show (u.2 (poissonGoodWordTickIndex w i)).1 = (w i).get i.property from hu.2 i]
    rw [Measure.map_congr heL, Measure.map_congr heR,
      ← Measure.map_map (hψ.comp hF) hLm, ← Measure.map_map (hψ.comp hG) hRm,
      ← Measure.restrict_map hLm (hL'm w), ← Measure.restrict_map hRm (hR'm w),
      hloadL, hloadR, ← Measure.map_map hψ hF, ← Measure.map_map hψ hG, hcomp]
  have hbound := abs_map_real_sub_le_of_matching_good_restrictions P Q hf hg L V
    hLvis hRvis hLdis hRdis hgood (MeasurableSet.of_discrete (s := A))
  have hbadL : (⋃ w, L w)ᶜ =
      {u | ∃ j : Fin k, 2 ≤ ∑ i : I, xiAnnularMeshArray u t j i} := by
    ext u
    simp only [Set.mem_compl_iff, Set.mem_iUnion, Set.mem_ofPred_eq]
    have h : (∃ w, u ∈ L w) ↔ ∃ w, poissonGoodWordCounts w = xiAnnularMeshArray u t :=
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
  have hl : P.real {u | ∃ j : Fin k, 2 ≤ ∑ i : I, xiAnnularMeshArray u t j i} ≤
      (R : ℝ) ^ 2 * (∑ j, (dt j : ℝ) ^ 2) / 2 := by
    let U : Set (Fin k → I → ℕ) := {z | ∃ j : Fin k, 2 ≤ ∑ i : I, z j i}
    let H (u : XiAnnularGraphicalInput) : Fin k → I → ℕ := xiAnnularMeshArray u t
    have hm : Measurable H := measurable_fst.comp hLm
    have hH : P.map H =
        Measure.pi (fun j => Measure.pi (fun i => poissonMeasure (r i * dt j))) := by
      change P.map (Prod.fst ∘ loadL) = _
      rw [← Measure.map_map measurable_fst hLm, hloadL, Measure.map_fst_prod,
        measure_univ, one_smul]
    change P.real (H ⁻¹' U) ≤ _
    rw [← map_measureReal_apply hm (MeasurableSet.of_discrete (s := U)), hH]
    let C : Set (I → ℕ) := {x | 2 ≤ ∑ i, x i}
    let S (j : Fin k) := (fun z : Fin k → I → ℕ => z j) ⁻¹' C
    have he : U = ⋃ j, S j := by ext z; simp [U, S, C]
    rw [he]
    refine (measureReal_iUnion_fintype_le S).trans ?_
    calc
      _ ≤ ∑ j : Fin k, (R : ℝ) ^ 2 * (dt j : ℝ) ^ 2 / 2 := by
        apply Finset.sum_le_sum
        intro j _
        unfold S
        rw [← map_measureReal_apply (measurable_pi_apply j) MeasurableSet.of_discrete,
          (measurePreserving_eval
            (fun j => Measure.pi (fun i => poissonMeasure (r i * dt j))) j).map_eq]
        have hb := pi_poisson_measureReal_two_events_le (fun i : I => r i * dt j)
        simpa only [NNReal.coe_mul, ← sum_mul, mul_pow, R, NNReal.coe_sum] using hb
      _ = _ := by rw [← sum_div, ← mul_sum]
  have hr : Q.real {u | ∃ j : Fin k, 2 ≤ c u.1 j} ≤
      (R : ℝ) ^ 2 * (∑ j, (dt j : ℝ) ^ 2) / 2 := by
    have hQ : Q.map Prod.fst = poissonCommonClockLaw R := by
      change ((poissonCommonClockLaw R).prod W).map Prod.fst = _
      rw [Measure.map_fst_prod, measure_univ, one_smul]
    let N : Set (ℝ≥0 → ℕ) := {z | ∃ j : Fin k, 2 ≤ c z j}
    have hN : MeasurableSet N :=
      hc (MeasurableSet.of_discrete (s := {v : Fin k → ℕ | ∃ j, 2 ≤ v j}))
    change Q.real (Prod.fst ⁻¹' N) ≤ _
    rw [← map_measureReal_apply measurable_fst hN, hQ]
    exact poissonCommonClockLaw_multiEventMesh_bound R hpos t ht
  rw [← hR]
  exact hbound.trans ((add_le_add hl hr).trans_eq (by ring))

end Rhone.Coalescent.ExchangeablePartition
