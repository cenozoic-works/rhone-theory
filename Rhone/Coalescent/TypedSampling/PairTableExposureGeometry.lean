/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.TypedSampling.TreeMRCAReconstruction
public import Rhone.Coalescent.FullARGMrcaPath
public import Rhone.Coalescent.TypedSampling.TreePIMMutation

/-! # Metric exposure of finite ultrametric MRCA tables -/

@[expose] public section
namespace Rhone.Coalescent.SmcPrime

open Finset MeasureTheory IntervalProcess
open scoped ENNReal

noncomputable def tableThresholdBlocks {N : ℕ} (d : PairMRCATable N) (t : ℝ) :=
  (univ : Finset (Fin N)).image (fun i => univ.filter (fun j => d i j ≤ ENNReal.ofReal t))

theorem mem_tableThresholdBlocks_iff_interval {N : ℕ} (d : PairMRCATable N)
    (hs : ∀ i j, d i j = d j i) (hu : ∀ i j k, d i k ≤ max (d i j) (d j k))
    (hdiag : ∀ i, d i i = 0) (t : ℝ) (c : Finset (Fin N)) :
    c ∈ tableThresholdBlocks d t ↔ c.Nonempty ∧
      mrcaCladeBirth d c ≤ ENNReal.ofReal t ∧ ENNReal.ofReal t < mrcaCladeDeath d c := by
  classical
  constructor
  · intro hc
    obtain ⟨i,_,rfl⟩ := mem_image.mp hc
    let s := (univ : Finset (Fin N)).filter (fun j => d i j ≤ ENNReal.ofReal t)
    have hb (j : Fin N) : j ∈ s ↔ d i j ≤ ENNReal.ofReal t := by simp [s]
    refine ⟨⟨i,(hb i).mpr (by rw [hdiag]; exact zero_le)⟩, ?_, ?_⟩
    · apply iSup_le fun j => iSup_le fun k => ?_
      split_ifs with h
      · exact (hu j i k).trans (max_le ((hs j i).trans_le ((hb j).mp h.1)) ((hb k).mp h.2))
      · exact zero_le
    · unfold mrcaCladeDeath
      rw [← Finset.inf_univ_eq_iInf, Finset.lt_inf_iff] <;> try exact ENNReal.ofReal_lt_top
      intro j _
      rw [← Finset.inf_univ_eq_iInf, Finset.lt_inf_iff] <;> try exact ENNReal.ofReal_lt_top
      intro k _
      split_ifs with h
      · refine lt_of_not_ge (fun hle => h.2 ((hb k).mpr ?_))
        exact (hu i j k).trans (max_le ((hb j).mp h.1) hle)
      · exact ENNReal.ofReal_lt_top
  · rintro ⟨⟨i,hi⟩,hb,hd⟩
    apply mem_image.mpr
    refine ⟨i,mem_univ _,?_⟩
    ext j
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · intro hj
      by_contra hne
      have hlt := hd.trans_le (iInf_le_of_le i (iInf_le_of_le j (by
        simp [hi,hne] : _ ≤ d i j)))
      exact (not_le_of_gt hlt) hj
    · intro hj
      exact (le_iSup_of_le i (le_iSup_of_le j (by
        simp [hi,hj] : d i j ≤ _))).trans hb

private theorem thresholdBlockCount_eq_sum {N : ℕ} (hN : 0 < N) (d : PairMRCATable N)
    (hs : ∀ i j, d i j = d j i) (hu : ∀ i j k, d i k ≤ max (d i j) (d j k))
    (hdiag : ∀ i, d i i = 0) (t : ℝ) :
    observedPreMRCAExposureRate d t =
      ∑ c : Finset (Fin N), if c ≠ ∅ ∧ c ≠ univ ∧
        mrcaCladeBirth d c ≤ ENNReal.ofReal t ∧ ENNReal.ofReal t < mrcaCladeDeath d c
        then 1 else 0 := by
  classical
  let B := tableThresholdBlocks d t
  have hblock (i : Fin N) : i ∈ (univ : Finset (Fin N)).filter
      (fun j => d i j ≤ ENNReal.ofReal t) := by simp [hdiag]
  have hnon (c : Finset (Fin N)) (hc : c ∈ B) : c ≠ ∅ :=
    ((mem_tableThresholdBlocks_iff_interval d hs hu hdiag t c).mp hc).1.ne_empty
  have hfull : univ ∈ B ↔ B.card ≤ 1 := by
    constructor
    · intro h
      obtain ⟨i,_,hi⟩ := mem_image.mp h
      have hall (j : Fin N) : (univ : Finset (Fin N)).filter
          (fun k => d j k ≤ ENNReal.ofReal t) = univ := by
        apply filter_true_of_mem
        intro k _
        have hh (l : Fin N) : d i l ≤ ENNReal.ofReal t := by
          have hm : l ∈ (univ : Finset (Fin N)).filter (fun k => d i k ≤ ENNReal.ofReal t) :=
            hi.symm ▸ mem_univ l
          exact (mem_filter.mp hm).2
        exact (hu j i k).trans (max_le ((hs j i).trans_le (hh j)) (hh k))
      apply card_le_one_iff.mpr
      intro a b ha hb
      obtain ⟨j,_,rfl⟩ := mem_image.mp ha
      obtain ⟨k,_,rfl⟩ := mem_image.mp hb
      rw [hall j, hall k]
    · intro h
      let i : Fin N := ⟨0,hN⟩
      let c := (univ : Finset (Fin N)).filter (fun j => d i j ≤ ENNReal.ofReal t)
      have hc : c ∈ B := mem_image.mpr ⟨i,mem_univ _,rfl⟩
      have he : c = univ := by
        apply eq_univ_of_forall
        intro j
        have hj : (univ : Finset (Fin N)).filter (fun k => d j k ≤ ENNReal.ofReal t) ∈ B :=
          mem_image.mpr ⟨j,mem_univ _,rfl⟩
        exact (card_le_one_iff.mp h hj hc) ▸ hblock j
      exact he ▸ hc
  have he (c : Finset (Fin N)) : (c ≠ ∅ ∧ c ≠ univ ∧
        mrcaCladeBirth d c ≤ ENNReal.ofReal t ∧ ENNReal.ofReal t < mrcaCladeDeath d c) ↔
      c ∈ B ∧ c ≠ univ := by
    rw [show c ∈ B ↔ c.Nonempty ∧ mrcaCladeBirth d c ≤ ENNReal.ofReal t ∧
      ENNReal.ofReal t < mrcaCladeDeath d c from
        mem_tableThresholdBlocks_iff_interval d hs hu hdiag t c,
      nonempty_iff_ne_empty]
    tauto
  simp_rw [he]
  rw [← sum_filter]
  have hfilter : univ.filter (fun c => c ∈ B ∧ c ≠ univ) = B.erase univ := by ext c; simp [and_comm]
  rw [hfilter, sum_const, nsmul_one]
  change (if 2 ≤ B.card then (B.card : ℝ≥0∞) else 0) = ((B.erase univ).card : ℝ≥0∞)
  by_cases h : 2 ≤ B.card
  · rw [ite_eq_left h, erase_eq_of_notMem (fun hmem => by have := hfull.mp hmem; omega)]
  · rw [ite_eq_right h]
    have hz : B.erase univ = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro c hc
      exact (mem_erase.mp hc).1 (card_le_one_iff.mp (by omega : B.card ≤ 1)
        (mem_erase.mp hc).2 (hfull.mpr (by omega)))
    simp [hz]

theorem observedPreMRCAExposure_eq_canonical_length {N : ℕ} (hN : 0 < N)
    (d : PairMRCATable N) (hfin : ∀ i j, d i j ≠ ⊤)
    (hs : ∀ i j, d i j = d j i) (hu : ∀ i j k, d i k ≤ max (d i j) (d j k))
    (hdiag : ∀ i, d i i = 0) :
    observedPreMRCAExposure d = ENNReal.ofReal (treeLength (canonicalMRCATree d)) := by
  classical
  let F (c : Finset (Fin N)) (t : ℝ) : ℝ≥0∞ :=
    if 0 ≤ t ∧ c ≠ ∅ ∧ c ≠ univ ∧ mrcaCladeBirth d c ≤ ENNReal.ofReal t ∧
      ENNReal.ofReal t < mrcaCladeDeath d c then 1 else 0
  have hF (c : Finset (Fin N)) :
      F c = if c = ∅ ∨ c = univ then fun _ => 0 else
        (Set.Ico (mrcaCladeBirth d c).toReal (mrcaCladeDeath d c).toReal).indicator 1 := by
    funext t
    by_cases hc : c = ∅ ∨ c = univ
    · rcases hc with h | h <;> simp [F,h]
    · have hn := not_or.mp hc
      have hl := mrcaCladeBirth_ne_top hfin c
      have hh := mrcaCladeDeath_ne_top hfin (nonempty_iff_ne_empty.mpr hn.1) hn.2
      have hlo : 0 ≤ (mrcaCladeBirth d c).toReal := ENNReal.toReal_nonneg
      rw [ite_eq_right hc, Set.indicator]
      by_cases ht : 0 ≤ t
      · have hb : mrcaCladeBirth d c ≤ ENNReal.ofReal t ↔
            (mrcaCladeBirth d c).toReal ≤ t := by
          conv_lhs => rw [← ENNReal.ofReal_toReal hl]
          exact ENNReal.ofReal_le_ofReal_iff ht
        have hd : ENNReal.ofReal t < mrcaCladeDeath d c ↔
            t < (mrcaCladeDeath d c).toReal := by
          conv_lhs => rw [← ENNReal.ofReal_toReal hh]
          exact ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht
        simp [F, ht, hn.1, hn.2, hb, hd, Set.mem_Ico]
      · simp [F, ht, Set.mem_Ico,
          show ¬ (mrcaCladeBirth d c).toReal ≤ t from fun h => ht (hlo.trans h)]
  have hFm (c : Finset (Fin N)) : Measurable (F c) := by
    rw [hF c]
    split_ifs
    · exact measurable_const
    · exact measurable_const.indicator measurableSet_Ico
  have he (c : Finset (Fin N)) :
      (∫⁻ t in Set.Ici (0 : ℝ), F c t) = ENNReal.ofReal (mrcaCladeLength d c) := by
    rw [hF c, mrcaCladeLength]
    by_cases hc : c = ∅ ∨ c = univ
    · simp [hc]
    · rw [ite_eq_right hc, ite_eq_right hc, lintegral_indicator_one measurableSet_Ico,
        Measure.restrict_apply measurableSet_Ico]
      have hsub : Set.Ico (mrcaCladeBirth d c).toReal (mrcaCladeDeath d c).toReal ⊆
          Set.Ici (0 : ℝ) := fun _ h => ENNReal.toReal_nonneg.trans h.1
      rw [Set.inter_eq_left.mpr hsub, Real.volume_Ico]
      simp
  have hsum : treeLength (canonicalMRCATree d) = ∑ c, mrcaCladeLength d c := by
    unfold treeLength
    simp only [canonicalMRCATree_branchLength]
    exact (Fintype.equivFin (Finset (Fin N))).symm.sum_comp _
  unfold observedPreMRCAExposure
  calc
    _ = ∫⁻ t in Set.Ici (0 : ℝ), ∑ c, F c t := by
      apply setLIntegral_congr_fun measurableSet_Ici
      intro t ht
      rw [thresholdBlockCount_eq_sum hN d hs hu hdiag]
      have ht' : 0 ≤ t := ht
      simp [F,ht']
    _ = _ := by
      rw [lintegral_finsetSum univ (fun c _ => hFm c), hsum,
        ENNReal.ofReal_sum_of_nonneg (fun c _ => by
          unfold mrcaCladeLength
          split_ifs <;> positivity)]
      exact sum_congr rfl fun c _ => he c

theorem canonicalMRCATree_positiveCarriers_laminar {N : ℕ} (d : PairMRCATable N)
    (hfin : ∀ i j, d i j ≠ ⊤) :
    let T := canonicalMRCATree d
    ∀ b c : Fin T.1, (positiveCarrier (T.2 b) ∩ positiveCarrier (T.2 c)).Nonempty →
      positiveCarrier (T.2 b) ⊆ positiveCarrier (T.2 c) ∨
        positiveCarrier (T.2 c) ⊆ positiveCarrier (T.2 b) := by
  classical
  intro T b c h
  have hb : 0 < branchLength (T.2 b) := by
    by_contra hzero
    simp [positiveCarrier,hzero] at h
  have hc : 0 < branchLength (T.2 c) := by
    by_contra hzero
    simp [positiveCarrier,hzero] at h
  simp only [positiveCarrier, ite_eq_left hb, ite_eq_left hc] at h ⊢
  let e := (Fintype.equivFin (Finset (Fin N))).symm
  change (e b ∩ e c).Nonempty at h
  change e b ⊆ e c ∨ e c ⊆ e b
  have hpos (k : Fin T.1) (hk : 0 < branchLength (T.2 k)) :
      mrcaCladeBirth d (e k) < mrcaCladeDeath d (e k) := by
    change 0 < branchLength ((canonicalMRCATree d).2 k) at hk
    rw [canonicalMRCATree_branchLength] at hk
    change 0 < mrcaCladeLength d (e k) at hk
    have hproper : ¬ (e k = ∅ ∨ e k = univ) := by
      intro hh
      simp [mrcaCladeLength,hh] at hk
    rw [mrcaCladeLength, ite_eq_right hproper, lt_max_iff] at hk
    have hl := mrcaCladeBirth_ne_top hfin (e k)
    have hh := mrcaCladeDeath_ne_top hfin (nonempty_iff_ne_empty.mpr (not_or.mp hproper).1)
      (not_or.mp hproper).2
    rw [← ENNReal.ofReal_toReal hl, ← ENNReal.ofReal_toReal hh,
      ENNReal.ofReal_lt_ofReal_iff_of_nonneg ENNReal.toReal_nonneg]
    exact sub_pos.mp (hk.resolve_left (lt_irrefl _))
  have hin {u v : Finset (Fin N)} (hinter : (u ∩ v).Nonempty)
      (hbirth : mrcaCladeBirth d u ≤ mrcaCladeBirth d v)
      (hv : mrcaCladeBirth d v < mrcaCladeDeath d v) : u ⊆ v := by
    obtain ⟨i,hi⟩ := hinter
    intro j hj
    by_contra hnot
    have hd : mrcaCladeDeath d v ≤ d i j :=
      iInf_le_of_le i (iInf_le_of_le j (by simp [(mem_inter.mp hi).2,hnot]))
    have hb' : d i j ≤ mrcaCladeBirth d u :=
      le_iSup_of_le i (le_iSup_of_le j (by simp [(mem_inter.mp hi).1,hj]))
    exact (not_le_of_gt hv) (hd.trans (hb'.trans hbirth))
  rcases le_total (mrcaCladeBirth d (e b)) (mrcaCladeBirth d (e c)) with hbc | hcb
  · exact Or.inl (hin h hbc (hpos c hc))
  · exact Or.inr (hin (by simpa [inter_comm] using h) hcb (hpos b hb))

end Rhone.Coalescent.SmcPrime
