/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.TypedSampling.PairTableExposureGeometry
public import Rhone.Coalescent.TypedSampling.TreePIMPairTable

/-! # Total length separating two leaves of a finite ultrametric table -/

@[expose] public section

namespace Rhone.Coalescent.SmcPrime

open Finset MeasureTheory
open scoped ENNReal NNReal

private theorem separatingThresholdBlocks_card {N : ℕ} (d : PairMRCATable N)
    (hs : ∀ i j, d i j = d j i) (hu : ∀ i j k, d i k ≤ max (d i j) (d j k))
    (hdiag : ∀ i, d i i = 0) (t : ℝ) (i j : Fin N) :
    ((tableThresholdBlocks d t).filter
      (fun c => ¬ (i ∈ c ↔ j ∈ c))).card =
        if d i j ≤ ENNReal.ofReal t then 0 else 2 := by
  classical
  let B (u : Fin N) := (univ : Finset (Fin N)).filter (fun k => d u k ≤ ENNReal.ofReal t)
  have hB (u v : Fin N) : v ∈ B u ↔ d u v ≤ ENNReal.ofReal t := by simp [B]
  have hself (u : Fin N) : u ∈ B u := (hB u u).mpr (by simp [hdiag])
  have heq (u v : Fin N) (h : v ∈ B u) : B u = B v := by
    ext w
    simp only [hB]
    have hev := (hB u v).mp h
    constructor
    · intro hw
      exact (hu v u w).trans (max_le ((hs v u).trans_le hev) hw)
    · intro hw
      exact (hu u v w).trans (max_le hev hw)
  by_cases hij : d i j ≤ ENNReal.ofReal t
  · have hj (u : Fin N) : i ∈ B u ↔ j ∈ B u := by
      simp only [hB]
      constructor
      · exact fun h => (hu u i j).trans (max_le h hij)
      · exact fun h => (hu u j i).trans (max_le h ((hs j i).trans_le hij))
    have hz : ((tableThresholdBlocks d t).filter (fun c => ¬ (i ∈ c ↔ j ∈ c))) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro c hc
      obtain ⟨hc, hsep⟩ := Finset.mem_filter.mp hc
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hc
      exact hsep (hj u)
    simp [hij, hz]
  · have hi : j ∉ B i := fun h => hij ((hB i j).mp h)
    have hj : i ∉ B j := fun h => hij ((hs i j).trans_le ((hB j i).mp h))
    have hn : B i ≠ B j := fun he => hj (he ▸ hself i)
    have he : ((tableThresholdBlocks d t).filter (fun c => ¬ (i ∈ c ↔ j ∈ c))) =
        {B i, B j} := by
      ext c
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hc, hsep⟩
        obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hc
        by_cases hui : i ∈ B u
        · exact Or.inl (heq u i hui)
        · by_cases huj : j ∈ B u
          · exact Or.inr (heq u j huj)
          · exact False.elim (hsep (iff_of_false hui huj))
      · rintro (rfl | rfl)
        · exact ⟨Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩,
            by simp [hself, hi]⟩
        · exact ⟨Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩,
            by simp [hself, hj]⟩
    simp [hij, he, Finset.card_insert_of_notMem, hn]

theorem sum_separating_mrcaCladeLength {N : ℕ} (d : PairMRCATable N)
    (hfin : ∀ i j, d i j ≠ ⊤) (hs : ∀ i j, d i j = d j i)
    (hu : ∀ i j k, d i k ≤ max (d i j) (d j k)) (hdiag : ∀ i, d i i = 0)
    (i j : Fin N) :
    ∑ c : Finset (Fin N), (if ¬ (i ∈ c ↔ j ∈ c) then mrcaCladeLength d c else 0) =
      2 * (d i j).toReal := by
  classical
  let F (c : Finset (Fin N)) (t : ℝ) : ℝ≥0∞ :=
    if 0 ≤ t ∧ ¬ (i ∈ c ↔ j ∈ c) ∧ c ∈ tableThresholdBlocks d t then 1 else 0
  have hc (c : Finset (Fin N)) (hsep : ¬ (i ∈ c ↔ j ∈ c)) : c.Nonempty ∧ c ≠ univ := by
    constructor
    · by_contra! h
      exact hsep (by simp [h])
    · intro h
      subst c
      exact hsep (by simp)
  have heq (c : Finset (Fin N)) :
      F c = if ¬ (i ∈ c ↔ j ∈ c) then
        (Set.Ico (mrcaCladeBirth d c).toReal (mrcaCladeDeath d c).toReal).indicator 1
        else fun _ => 0 := by
    funext t
    by_cases hsep : ¬ (i ∈ c ↔ j ∈ c)
    · have hn := hc c hsep
      have hl := mrcaCladeBirth_ne_top hfin c
      have hh := mrcaCladeDeath_ne_top hfin hn.1 hn.2
      by_cases ht : 0 ≤ t
      · have hb : mrcaCladeBirth d c ≤ ENNReal.ofReal t ↔
            (mrcaCladeBirth d c).toReal ≤ t := by
          conv_lhs => rw [← ENNReal.ofReal_toReal hl]
          exact ENNReal.ofReal_le_ofReal_iff ht
        have hd : ENNReal.ofReal t < mrcaCladeDeath d c ↔
            t < (mrcaCladeDeath d c).toReal := by
          conv_lhs => rw [← ENNReal.ofReal_toReal hh]
          exact ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht
        simp [F, ht, hsep, mem_tableThresholdBlocks_iff_interval d hs hu hdiag, hn.1, hb, hd,
          Set.indicator, Set.mem_Ico]
      · have hnle : ¬ (mrcaCladeBirth d c).toReal ≤ t :=
          fun h => ht (ENNReal.toReal_nonneg.trans h)
        simp [F, ht, hsep, Set.indicator, Set.mem_Ico, hnle]
    · simp [F, hsep]
  have hFm (c : Finset (Fin N)) : Measurable (F c) := by
    rw [heq]
    by_cases hsep : ¬ (i ∈ c ↔ j ∈ c)
    · rw [ite_eq_left hsep]
      exact measurable_const.indicator measurableSet_Ico
    · rw [ite_eq_right hsep]
      exact measurable_const
  have hFi (c : Finset (Fin N)) :
      (∫⁻ t, F c t) =
        ENNReal.ofReal (if ¬ (i ∈ c ↔ j ∈ c) then mrcaCladeLength d c else 0) := by
    rw [heq]
    by_cases hsep : ¬ (i ∈ c ↔ j ∈ c)
    · have hh := hc c hsep
      rw [ite_eq_left hsep, ite_eq_left hsep, lintegral_indicator_one measurableSet_Ico,
        Real.volume_Ico, mrcaCladeLength]
      simp [hh.1.ne_empty, hh.2]
    · simp [hsep]
  have hsum (t : ℝ) : (∑ c, F c t) =
      (Set.Ico 0 (d i j).toReal).indicator (fun _ => 2) t := by
    by_cases ht : 0 ≤ t
    · have hti : d i j ≤ ENNReal.ofReal t ↔ (d i j).toReal ≤ t := by
        conv_lhs => rw [← ENNReal.ofReal_toReal (hfin i j)]
        exact ENNReal.ofReal_le_ofReal_iff ht
      have hs' : (∑ c : Finset (Fin N), F c t) =
          (((tableThresholdBlocks d t).filter
            (fun c => ¬ (i ∈ c ↔ j ∈ c))).card : ℝ≥0∞) := by
        simp only [F, ht, true_and, ← Finset.sum_filter]
        rw [Finset.sum_const, nsmul_one]
        have hf : (univ : Finset (Finset (Fin N))).filter
            (fun c => ¬ (i ∈ c ↔ j ∈ c) ∧ c ∈ tableThresholdBlocks d t) =
          (tableThresholdBlocks d t).filter (fun c => ¬ (i ∈ c ↔ j ∈ c)) := by
          ext c
          simp [and_comm]
        rw [hf]
      rw [hs', separatingThresholdBlocks_card d hs hu hdiag]
      by_cases hij : d i j ≤ ENNReal.ofReal t
      · simp [hij, Set.indicator, Set.mem_Ico, ht, not_lt.mpr (hti.mp hij)]
      · simp [hij, Set.indicator, Set.mem_Ico, ht, lt_of_not_ge (fun h => hij (hti.mpr h))]
    · simp [F, ht, Set.indicator, Set.mem_Ico]
  have hnon (c : Finset (Fin N)) :
      0 ≤ if ¬ (i ∈ c ↔ j ∈ c) then mrcaCladeLength d c else 0 := by
    by_cases hsep : ¬ (i ∈ c ↔ j ∈ c)
    · rw [ite_eq_left hsep]
      unfold mrcaCladeLength
      split_ifs <;> positivity
    · rw [ite_eq_right hsep]
  apply (ENNReal.ofReal_eq_ofReal_iff (Finset.sum_nonneg fun c _ => hnon c) (by positivity)).mp
  rw [ENNReal.ofReal_sum_of_nonneg (fun c _ => hnon c)]
  simp_rw [← hFi]
  rw [← lintegral_finsetSum _ (fun c _ => hFm c)]
  simp_rw [hsum]
  rw [lintegral_indicator measurableSet_Ico, lintegral_const, Measure.restrict_apply_univ,
    Real.volume_Ico, sub_zero, ENNReal.ofReal_mul (by norm_num)]
  norm_num

theorem pairTablePIMMutationKernel_pair {N K : ℕ} (π : PMF (Fin K)) (θ : ℝ≥0)
    (d : PairMRCATable N) (hfin : ∀ i j, d i j ≠ ⊤)
    (hs : ∀ i j, d i j = d j i) (hu : ∀ i j k, d i k ≤ max (d i j) (d j k))
    (hdiag : ∀ i, d i i = 0) (i j : Fin N) (u v : Fin K) :
    pairTablePIMMutationKernel π θ d {w | w i = u ∧ w j = v} =
      let p := ENNReal.ofReal (Real.exp (-((θ : ℝ) * (d i j).toReal)))
      p * (if u = v then π u else 0) + (1 - p) * (π u * π v) := by
  classical
  rw [pairTablePIMMutationKernel, ProbabilityTheory.Kernel.comap_apply,
    treePIMMutationKernel_pair_separating_length_of_laminar π θ _
      (canonicalMRCATree_positiveCarriers_laminar d hfin)]
  let T := canonicalMRCATree d
  have hsum :
      (∑ k ∈ (univ : Finset (Fin T.1)).filter
        (fun k => 0 < branchLength (T.2 k) ∧ ¬ (i ∈ (T.2 k).1 ↔ j ∈ (T.2 k).1)),
        branchLength (T.2 k)) = 2 * (d i j).toReal := by
    rw [Finset.sum_filter, ← sum_separating_mrcaCladeLength d hfin hs hu hdiag i j]
    let e := (Fintype.equivFin (Finset (Fin N))).symm
    let G (c : Finset (Fin N)) := if ¬ (i ∈ c ↔ j ∈ c) then mrcaCladeLength d c else 0
    change (∑ k : Fin T.1, _) = ∑ c, G c
    rw [← e.sum_comp G]
    apply Finset.sum_congr rfl
    intro k _
    have hk : (T.2 k).1 = e k := rfl
    rw [hk]
    change (if 0 < branchLength ((canonicalMRCATree d).2 k) ∧
        ¬ (i ∈ e k ↔ j ∈ e k) then branchLength ((canonicalMRCATree d).2 k) else 0) =
      G (e k)
    have hnon : 0 ≤ branchLength ((canonicalMRCATree d).2 k) := branchLength_nonneg _
    rw [canonicalMRCATree_branchLength] at hnon ⊢
    change (if 0 < mrcaCladeLength d (e k) ∧ ¬ (i ∈ e k ↔ j ∈ e k)
      then mrcaCladeLength d (e k) else 0) = G (e k)
    by_cases hp : 0 < mrcaCladeLength d (e k)
    · simp [hp, G]
    · simp [le_antisymm (le_of_not_gt hp) hnon, G]
  dsimp only
  rw [hsum, show -((θ : ℝ) / 2) * (2 * (d i j).toReal) =
    -((θ : ℝ) * (d i j).toReal) by ring]

end Rhone.Coalescent.SmcPrime
