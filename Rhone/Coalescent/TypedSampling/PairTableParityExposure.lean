/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.TypedSampling.PairTableExposureGeometry
public import Mathlib.MeasureTheory.Integral.Prod

/-! # Odd descendant exposure of a pairwise MRCA table -/

@[expose] public section

namespace Rhone.Coalescent.SmcPrime

open Finset MeasureTheory IntervalProcess
open scoped ENNReal NNReal

noncomputable def tableParityRate {N : ℕ} (d : PairMRCATable N) (S : Finset (Fin N))
    (t : ℝ) : ℝ≥0∞ :=
  ((tableThresholdBlocks d t).filter (fun c => ¬ Even (S ∩ c).card)).card

noncomputable def tableParityExposure {N : ℕ} (d : PairMRCATable N) (S : Finset (Fin N)) :
    ℝ≥0∞ := ∫⁻ t in Set.Ici (0 : ℝ), tableParityRate d S t

theorem tableParityExposure_measurable {N : ℕ} (S : Finset (Fin N)) :
    Measurable (fun d : PairMRCATable N => tableParityExposure d S) := by
  classical
  let B (z : PairMRCATable N × ℝ) (i j : Fin N) : Bool :=
    if z.1 i j ≤ ENNReal.ofReal z.2 then true else false
  let H (b : Fin N → Fin N → Bool) : ℝ≥0∞ :=
    (((univ : Finset (Fin N)).image (fun i => univ.filter (fun j => b i j = true))).filter
      (fun c => ¬ Even (S ∩ c).card)).card
  have hB : Measurable B := by
    refine measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j => ?_
    exact measurable_const.ite
      (measurableSet_le
        ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp measurable_fst))
        (ENNReal.measurable_ofReal.comp measurable_snd)) measurable_const
  have hH : Measurable H := Measurable.of_discrete
  have he : (fun z : PairMRCATable N × ℝ => tableParityRate z.1 S z.2) = H ∘ B := by
    funext z
    simp [tableParityRate, tableThresholdBlocks, Function.comp_apply, H, B]
  unfold tableParityExposure
  apply Measurable.lintegral_prod_right
  change Measurable (fun z : PairMRCATable N × ℝ => tableParityRate z.1 S z.2)
  rw [he]
  exact hH.comp hB

theorem tableParityExposure_eq_canonical_length {N : ℕ} (d : PairMRCATable N)
    (S : Finset (Fin N)) (hS : Even S.card) (hfin : ∀ i j, d i j ≠ ⊤)
    (hs : ∀ i j, d i j = d j i) (hu : ∀ i j k, d i k ≤ max (d i j) (d j k))
    (hdiag : ∀ i, d i i = 0) :
    tableParityExposure d S = ENNReal.ofReal (treeParityLength (canonicalMRCATree d) S) := by
  classical
  let V : Finset (Finset (Fin N)) := univ.filter (fun c => ¬ Even (S ∩ c).card)
  let F (c : Finset (Fin N)) : ℝ → ℝ≥0∞ :=
    (Set.Ico (mrcaCladeBirth d c).toReal (mrcaCladeDeath d c).toReal).indicator 1
  have hproper (c) (hc : c ∈ V) : c ≠ ∅ ∧ c ≠ univ := by
    have hp := (mem_filter.mp hc).2
    constructor
    · intro he
      simp [he] at hp
    · intro he
      exact hp (by simpa [he] using hS)
  have hsum (t : ℝ) (ht : 0 ≤ t) : tableParityRate d S t = ∑ c ∈ V, F c t := by
    rw [tableParityRate]
    have hset : (tableThresholdBlocks d t).filter (fun c => ¬ Even (S ∩ c).card) =
        V.filter (fun c => t ∈
          Set.Ico (mrcaCladeBirth d c).toReal (mrcaCladeDeath d c).toReal) := by
      ext c
      simp only [mem_filter, V, mem_univ, true_and]
      rw [and_comm]
      apply and_congr_right
      intro hc
      have hp := hproper c (mem_filter.mpr ⟨mem_univ _, hc⟩)
      have hl := mrcaCladeBirth_ne_top hfin c
      have hh := mrcaCladeDeath_ne_top hfin (nonempty_iff_ne_empty.mpr hp.1) hp.2
      rw [mem_tableThresholdBlocks_iff_interval d hs hu hdiag,
        ← ENNReal.ofReal_toReal hl, ← ENNReal.ofReal_toReal hh,
        ENNReal.ofReal_le_ofReal_iff ht, ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht, Set.mem_Ico]
      simp [nonempty_iff_ne_empty, hp.1]
    rw [hset, ← nsmul_one, ← sum_const, sum_filter]
    simp [F, Set.indicator]
  have hexp (c) (hc : c ∈ V) :
      (∫⁻ t in Set.Ici (0 : ℝ), F c t) = ENNReal.ofReal (mrcaCladeLength d c) := by
    have hp := hproper c hc
    have hsub : Set.Ico (mrcaCladeBirth d c).toReal (mrcaCladeDeath d c).toReal ⊆
        Set.Ici (0 : ℝ) := fun _ h => ENNReal.toReal_nonneg.trans h.1
    dsimp only [F]
    rw [lintegral_indicator_one measurableSet_Ico, Measure.restrict_apply measurableSet_Ico,
      Set.inter_eq_left.mpr hsub, Real.volume_Ico, mrcaCladeLength,
      ite_eq_right (not_or.mpr hp)]
    simp
  have hcanonical : treeParityLength (canonicalMRCATree d) S = ∑ c ∈ V, mrcaCladeLength d c := by
    unfold treeParityLength
    simp only [canonicalMRCATree_branchLength]
    rw [sum_filter]
    have h := (Fintype.equivFin (Finset (Fin N))).symm.sum_comp
      (fun c => if Even (S ∩ c).card then 0 else mrcaCladeLength d c)
    change (∑ x, if Even (S ∩ (Fintype.equivFin (Finset (Fin N))).symm x).card then 0
      else mrcaCladeLength d ((Fintype.equivFin (Finset (Fin N))).symm x)) = _
    rw [h]
    apply sum_congr rfl
    intro c _
    split_ifs <;> simp_all
  rw [tableParityExposure, hcanonical, ENNReal.ofReal_sum_of_nonneg (fun c _ => by
    unfold mrcaCladeLength
    split_ifs <;> positivity)]
  calc
    _ = ∫⁻ t in Set.Ici (0 : ℝ), ∑ c ∈ V, F c t :=
      setLIntegral_congr_fun measurableSet_Ici hsum
    _ = _ := by
      have hF (c : Finset (Fin N)) : Measurable (F c) :=
        measurable_const.indicator measurableSet_Ico
      rw [lintegral_finsetSum V (fun c _ => hF c)]
      exact sum_congr rfl hexp

end Rhone.Coalescent.SmcPrime
