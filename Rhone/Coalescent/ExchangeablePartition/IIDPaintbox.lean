/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.ExchangeablePartition.ExchangeablePartitionLabels
public import Rhone.Coalescent.ExchangeablePartition.RankedPaintbox
public import Rhone.Coalescent.ExchangeablePartition.RankedAtomEnumeration

/-! # Ranked paintboxes for equality partitions of iid real samples -/

@[expose] public section

namespace Rhone.Coalescent.ExchangeablePartition

open MeasureTheory Set Function Filter
open ProbabilityTheory
open scoped ENNReal

noncomputable def realAtoms (μ : Measure ℝ) : Set ℝ := {x | 0 < μ {x}}

theorem countable_realAtoms (μ : Measure ℝ) [IsFiniteMeasure μ] : (realAtoms μ).Countable := by
  simpa [realAtoms] using
    (Measure.countable_meas_level_set_pos (μ := μ) (g := id) measurable_id)

open Classical in
noncomputable def atomColour (μ : Measure ℝ) (c : realAtoms μ ↪ ℕ) (x : ℝ) : ℕ :=
  if hx : x ∈ realAtoms μ then c ⟨x, hx⟩ + 1 else 0

theorem atomColour_zero_iff (μ : Measure ℝ) (c : realAtoms μ ↪ ℕ) (x : ℝ) :
    atomColour μ c x = 0 ↔ μ {x} = 0 := by
  classical
  unfold atomColour
  split_ifs with hx
  · have hp : μ {x} ≠ 0 := ne_of_gt hx
    simpa only [false_iff] using hp
  · simp only [realAtoms, mem_ofPred_eq, not_lt, nonpos_iff_eq_zero] at hx
    simp only [hx]

theorem atomColour_pos_eq_iff (μ : Measure ℝ) (c : realAtoms μ ↪ ℕ) (x y : ℝ) :
    atomColour μ c x = atomColour μ c y ∧ 1 ≤ atomColour μ c x ↔
      x = y ∧ 0 < μ {x} := by
  classical
  constructor
  · rintro ⟨hxy, hxpos⟩
    have hx : x ∈ realAtoms μ := by
      by_contra hn
      simp only [atomColour, dite_eq_right hn] at hxpos
      omega
    have hy : y ∈ realAtoms μ := by
      by_contra hn
      simp only [atomColour, dite_eq_left hx, dite_eq_right hn] at hxy
      omega
    have hc : c ⟨x, hx⟩ = c ⟨y, hy⟩ := by
      simpa only [atomColour, dite_eq_left hx, dite_eq_left hy, Nat.add_right_cancel_iff] using hxy
    exact ⟨congrArg Subtype.val (c.injective hc), hx⟩
  · rintro ⟨rfl, hx⟩
    have hmem : x ∈ realAtoms μ := hx
    exact ⟨rfl, by simp only [atomColour, dite_eq_left hmem]; omega⟩

theorem measurable_atomColour (μ : Measure ℝ) [IsFiniteMeasure μ] (c : realAtoms μ ↪ ℕ) :
    Measurable (atomColour μ c) := by
  classical
  apply measurable_to_countable'
  intro n
  change MeasurableSet {x | atomColour μ c x = n}
  by_cases hn : n = 0
  · subst n
    have hs : {x | atomColour μ c x = 0} = (realAtoms μ)ᶜ := by
      ext x
      simp only [atomColour_zero_iff, mem_compl_iff, realAtoms, mem_ofPred_eq, not_lt,
        nonpos_iff_eq_zero]
    rw [hs]
    exact (countable_realAtoms μ).measurableSet.compl
  · apply Set.Countable.measurableSet
    apply (countable_realAtoms μ).mono
    intro x hx
    by_contra hatom
    have hz : atomColour μ c x = 0 := by simp only [atomColour, dite_eq_right hatom]
    exact hn ((hz.symm.trans hx).symm)

theorem iid_repeated_colours_are_atoms (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (i j : ℕ) (hij : i ≠ j) :
    ∀ᵐ u ∂Measure.infinitePi (fun _ : ℕ => μ), u i = u j → u i ∈ realAtoms μ := by
  let η := Measure.infinitePi (fun _ : ℕ => μ)
  have hind : iIndepFun (fun n : ℕ => fun u : ℕ → ℝ => u n) η :=
    iIndepFun_infinitePi (X := fun (_ : ℕ) (x : ℝ) => x) (fun _ => measurable_id)
  have hmap : η.map (fun u => (u i, u j)) = μ.prod μ := by
    rw [(hind.indepFun hij).map_prod_eq_prod_map_map
      (measurable_pi_apply i).aemeasurable (measurable_pi_apply j).aemeasurable]
    rw [Measure.infinitePi_map_eval, Measure.infinitePi_map_eval]
  let D : Set (ℝ × ℝ) := {x | x.1 = x.2 ∧ x.1 ∉ realAtoms μ}
  have hd : MeasurableSet D :=
    (measurableSet_eq_fun measurable_fst measurable_snd).inter
      (measurable_fst (countable_realAtoms μ).measurableSet.compl)
  have hzero : (μ.prod μ) D = 0 := by
    rw [Measure.prod_apply hd]
    have hsec (x : ℝ) : μ (Prod.mk x ⁻¹' D) = 0 := by
      by_cases hx : x ∈ realAtoms μ
      · have he : Prod.mk x ⁻¹' D = ∅ := by
          ext y
          simp only [mem_preimage, D, mem_ofPred_eq, hx, not_true_eq_false, and_false,
            notMem_empty]
        rw [he, measure_empty]
      · have hz : μ {x} = 0 := by
          simpa only [realAtoms, mem_ofPred_eq, not_lt, nonpos_iff_eq_zero] using hx
        have he : Prod.mk x ⁻¹' D = {x} := by
          ext y
          simp only [mem_preimage, D, mem_ofPred_eq, hx, not_false_eq_true, and_true,
            mem_singleton_iff]
          exact eq_comm
        rw [he, hz]
    simp only [hsec, lintegral_zero]
  rw [ae_iff]
  simp only [not_imp]
  change η ((fun u => (u i, u j)) ⁻¹' D) = 0
  have he := Measure.map_apply (μ := η) (f := fun u : ℕ → ℝ => (u i, u j))
    ((measurable_pi_apply i).prodMk (measurable_pi_apply j)) hd
  rw [hmap] at he
  exact he.symm.trans hzero

theorem iid_realEqualityPartition_eq_paintbox (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (c : realAtoms μ ↪ ℕ) :
    ∀ᵐ u ∂Measure.infinitePi (fun _ : ℕ => μ),
      realEqualityPartition u = paintboxRel (fun i => atomColour μ c (u i)) := by
  have h : ∀ᵐ u ∂Measure.infinitePi (fun _ : ℕ => μ),
      ∀ i j, i ≠ j → u i = u j → u i ∈ realAtoms μ := by
    apply ae_all_iff.mpr
    intro i
    apply ae_all_iff.mpr
    intro j
    by_cases hij : i = j
    · exact ae_of_all _ (fun _ hne => False.elim (hne hij))
    · exact (iid_repeated_colours_are_atoms μ i j hij).mono (fun _ hu _ => hu)
  filter_upwards [h] with u hu
  apply Setoid.ext
  intro i j
  constructor
  · intro hij
    by_cases heq : i = j
    · exact (paintboxRel_rel _ i j).mpr (Or.inl heq)
    · have hc := (atomColour_pos_eq_iff μ c (u i) (u j)).mpr ⟨hij, hu i j heq hij⟩
      exact (paintboxRel_rel _ i j).mpr (Or.inr hc)
  · intro hr
    rcases (paintboxRel_rel _ i j).mp hr with heq | hc
    · exact congrArg u heq
    · exact ((atomColour_pos_eq_iff μ c (u i) (u j)).mp hc).1

noncomputable def atomColourPMF (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (c : realAtoms μ ↪ ℕ) : PMF ℕ := by
  have : IsProbabilityMeasure (μ.map (atomColour μ c)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_atomColour μ c).aemeasurable).mpr
      inferInstance
  exact (μ.map (atomColour μ c)).toPMF

theorem atomColourPMF_toMeasure (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (c : realAtoms μ ↪ ℕ) : (atomColourPMF μ c).toMeasure = μ.map (atomColour μ c) := by
  unfold atomColourPMF
  exact Measure.toPMF_toMeasure _

theorem iid_realEqualityPartition_law (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (c : realAtoms μ ↪ ℕ) :
    (Measure.infinitePi (fun _ : ℕ => μ)).map realEqualityPartition =
      paintboxLaw (atomColourPMF μ c) := by
  let F : (ℕ → ℝ) → ℕ → ℕ := fun u i => atomColour μ c (u i)
  have hF : Measurable F := Measurable.of_eval fun i =>
    (measurable_atomColour μ c).comp (measurable_pi_apply i)
  have hcol : (Measure.infinitePi (fun _ : ℕ => μ)).map F =
      iidColourMeasure (atomColourPMF μ c) := by
    rw [iidColourMeasure, atomColourPMF_toMeasure]
    exact Measure.infinitePi_map_pi (fun _ : ℕ => μ) (fun _ => measurable_atomColour μ c)
  calc
    (Measure.infinitePi (fun _ : ℕ => μ)).map realEqualityPartition =
        (Measure.infinitePi (fun _ : ℕ => μ)).map (paintboxRel ∘ F) :=
      Measure.map_congr (iid_realEqualityPartition_eq_paintbox μ c)
    _ = ((Measure.infinitePi (fun _ : ℕ => μ)).map F).map paintboxRel :=
      (Measure.map_map (measurable_paintboxRel (fun i => measurable_pi_apply i)) hF).symm
    _ = paintboxLaw (atomColourPMF μ c) := by rw [hcol]; rfl

theorem atomColourPMF_apply_pos (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (c : realAtoms μ ↪ ℕ) (n : ℕ) :
    atomColourPMF μ c (n + 1) = ∑' a : realAtoms μ, if c a = n then μ {a.val} else 0 := by
  classical
  have : Countable (realAtoms μ) := (countable_realAtoms μ).to_subtype
  have heq : atomColour μ c ⁻¹' {n + 1} =
      ⋃ a : realAtoms μ, if c a = n then {a.val} else ∅ := by
    ext x
    simp only [mem_preimage, mem_singleton_iff, mem_iUnion]
    constructor
    · intro hx
      have hm : x ∈ realAtoms μ := by
        by_contra hm
        simp only [atomColour, dite_eq_right hm] at hx
        omega
      refine ⟨⟨x, hm⟩, ?_⟩
      have hc : c ⟨x, hm⟩ = n := by
        simpa only [atomColour, dite_eq_left hm, Nat.add_right_cancel_iff] using hx
      simp only [hc, ite_true, mem_singleton]
    · rintro ⟨a, ha⟩
      split_ifs at ha with hc
      · rcases ha with rfl
        simp only [atomColour, dite_eq_left a.property, hc]
      · exact False.elim ha
  have hd : Pairwise (Disjoint on fun a : realAtoms μ =>
      if c a = n then ({a.val} : Set ℝ) else ∅) := by
    intro a b hab
    change Disjoint (if c a = n then {a.val} else ∅) (if c b = n then {b.val} else ∅)
    split_ifs <;> try simp only [disjoint_empty, empty_disjoint]
    exact disjoint_singleton.mpr (fun h => hab (Subtype.ext h))
  unfold atomColourPMF
  rw [Measure.toPMF_apply, Measure.map_apply (measurable_atomColour μ c)
    (measurableSet_singleton _), heq, measure_iUnion hd]
  · apply tsum_congr
    intro a
    split_ifs <;> simp only [measure_empty]
  · intro a
    by_cases ha : c a = n
    · rw [ite_eq_left ha]
      exact measurableSet_singleton _
    · rw [ite_eq_right ha]
      exact MeasurableSet.empty

theorem tsum_realAtoms_le_one (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    (∑' a : realAtoms μ, μ {a.val}) ≤ 1 := by
  have : Countable (realAtoms μ) := (countable_realAtoms μ).to_subtype
  have hd : Pairwise (Disjoint on fun a : realAtoms μ => ({a.val} : Set ℝ)) := by
    intro a b hab
    exact disjoint_singleton.mpr (fun h => hab (Subtype.ext h))
  rw [← measure_iUnion hd (fun a => measurableSet_singleton a.val)]
  calc
    μ (⋃ a : realAtoms μ, {a.val}) ≤ μ univ := measure_mono (subset_univ _)
    _ = 1 := measure_univ

theorem iid_realEqualityPartition_ranked_exists (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    ∃ p : RankedMass,
      (Measure.infinitePi (fun _ : ℕ => μ)).map realEqualityPartition = paintboxLaw p.1 := by
  have : Countable (realAtoms μ) := (countable_realAtoms μ).to_subtype
  have hfinite : (∑' a : realAtoms μ, μ {a.val}) ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (tsum_realAtoms_le_one μ)
  obtain ⟨c, _, hc⟩ := exists_antitone_weight_embedding
    (fun a : realAtoms μ => μ {a.val}) (fun a => a.property) hfinite
  have hmono : Antitone (fun n => atomColourPMF μ c (n + 1)) := by
    simpa only [atomColourPMF_apply_pos] using hc
  exact ⟨⟨atomColourPMF μ c, hmono⟩, iid_realEqualityPartition_law μ c⟩

end Rhone.Coalescent.ExchangeablePartition
