/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Statistics.EValues.CompositeNullBetting
public import Rhone.Statistics.EValues.BallEnclosure

/-! # Pairwise divergence, Hudson F_ST, Cruickshank-Hahn confounding, and PBS -/

@[expose] public section

open Filter Finset MeasureTheory ProbabilityTheory
open scoped BigOperators Topology

namespace Rhone.Statistics.Differentiation.Divergence

open Rhone.Statistics.ObservationChannel
open Rhone.Statistics.DependenceBudget
open Rhone.Statistics.DependentPairedTest
open Rhone.Statistics.EValues

section PopulationDivergenceAndFst

def piPop (p : ℝ) : ℝ :=
  2 * p * (1 - p)

def dXYPop (pX pY : ℝ) : ℝ :=
  pX * (1 - pY) + (1 - pX) * pY

noncomputable def daPop (pX pY : ℝ) : ℝ :=
  dXYPop pX pY - (piPop pX + piPop pY) / 2

def hudsonFstNumPop (pX pY : ℝ) : ℝ :=
  (pX - pY) ^ 2

def hudsonFstDenPop (pX pY : ℝ) : ℝ :=
  dXYPop pX pY

noncomputable def hudsonFstPop (pX pY : ℝ) : ℝ :=
  hudsonFstNumPop pX pY / hudsonFstDenPop pX pY

theorem daPop_eq_sq (pX pY : ℝ) :
    daPop pX pY = (pX - pY) ^ 2 := by
  unfold daPop dXYPop piPop
  ring

theorem hudsonFstPop_eq_one_sub_pi_div_dXY {pX pY : ℝ} (hd : dXYPop pX pY ≠ 0) :
    hudsonFstPop pX pY = 1 - ((piPop pX + piPop pY) / 2) / dXYPop pX pY := by
  unfold hudsonFstPop hudsonFstNumPop hudsonFstDenPop
  rw [← daPop_eq_sq]
  unfold daPop
  rw [sub_div, div_self hd]

theorem hudsonFstPop_mem_Icc {pX pY : ℝ} (hX0 : 0 ≤ pX) (hX1 : pX ≤ 1)
    (hY0 : 0 ≤ pY) (hY1 : pY ≤ 1) :
    0 ≤ hudsonFstPop pX pY ∧ hudsonFstPop pX pY ≤ 1 := by
  have hd_nonneg : 0 ≤ dXYPop pX pY := by
    unfold dXYPop
    nlinarith
  have hpi_nonneg : 0 ≤ (piPop pX + piPop pY) / 2 := by
    unfold piPop
    nlinarith
  constructor
  · unfold hudsonFstPop hudsonFstNumPop hudsonFstDenPop
    exact div_nonneg (sq_nonneg _) hd_nonneg
  · unfold hudsonFstPop hudsonFstNumPop hudsonFstDenPop
    by_cases hd0 : dXYPop pX pY = 0
    · rw [hd0, div_zero]
      norm_num
    · have hd_pos : 0 < dXYPop pX pY := lt_of_le_of_ne hd_nonneg (Ne.symm hd0)
      rw [div_le_one hd_pos]
      have hdiff : dXYPop pX pY - (pX - pY) ^ 2 = (piPop pX + piPop pY) / 2 := by
        unfold dXYPop piPop
        ring
      linarith

end PopulationDivergenceAndFst

section UnbiasedFiniteSampleEstimators

noncomputable def sampleFreq (n : ℕ) (k : Fin (n + 1)) : ℝ :=
  (k : ℝ) / (n : ℝ)

noncomputable def piHat (n : ℕ) (k : Fin (n + 1)) : ℝ :=
  2 * (k : ℝ) * ((n : ℝ) - (k : ℝ)) / ((n : ℝ) * ((n : ℝ) - 1))

noncomputable def dXYHat (nX nY : ℕ) (kX : Fin (nX + 1)) (kY : Fin (nY + 1)) : ℝ :=
  sampleFreq nX kX * (1 - sampleFreq nY kY) + (1 - sampleFreq nX kX) * sampleFreq nY kY

noncomputable def hudsonFstNumHat (nX nY : ℕ) (kX : Fin (nX + 1)) (kY : Fin (nY + 1)) : ℝ :=
  (sampleFreq nX kX - sampleFreq nY kY) ^ 2 -
    sampleFreq nX kX * (1 - sampleFreq nX kX) / ((nX : ℝ) - 1) -
    sampleFreq nY kY * (1 - sampleFreq nY kY) / ((nY : ℝ) - 1)

noncomputable def daHat (nX nY : ℕ) (kX : Fin (nX + 1)) (kY : Fin (nY + 1)) : ℝ :=
  hudsonFstNumHat nX nY kX kY

noncomputable def hudsonFstDenHat (nX nY : ℕ) (kX : Fin (nX + 1)) (kY : Fin (nY + 1)) : ℝ :=
  dXYHat nX nY kX kY

lemma hudsonFstNumHat_eq_dXYHat_sub_piHat {nX nY : ℕ} (hnX : 2 ≤ nX) (hnY : 2 ≤ nY)
    (kX : Fin (nX + 1)) (kY : Fin (nY + 1)) :
    hudsonFstNumHat nX nY kX kY =
      dXYHat nX nY kX kY - (piHat nX kX + piHat nY kY) / 2 := by
  have hnX0 : (nX : ℝ) ≠ 0 := by exact_mod_cast (by omega : nX ≠ 0)
  have hnY0 : (nY : ℝ) ≠ 0 := by exact_mod_cast (by omega : nY ≠ 0)
  have hnX1 : (nX : ℝ) - 1 ≠ 0 := by
    have h : (2 : ℝ) ≤ (nX : ℝ) := by exact_mod_cast hnX
    linarith
  have hnY1 : (nY : ℝ) - 1 ≠ 0 := by
    have h : (2 : ℝ) ≤ (nY : ℝ) := by exact_mod_cast hnY
    linarith
  unfold hudsonFstNumHat dXYHat piHat sampleFreq
  field_simp [hnX0, hnY0, hnX1, hnY1]
  ring

theorem piHat_unbiased {n : ℕ} (hn : 2 ≤ n) (p : ℝ) :
    ∑ k : Fin (n + 1), Rhone.Statistics.SelectionInference.TwoTimeTests.binomProb n k.1 p * piHat n k = piPop p := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  have hcast_eq : 2 + m = m + 2 := by omega
  rw [hcast_eq]
  unfold piHat
  rw [Fin.sum_univ_eq_sum_range (fun k =>
    Rhone.Statistics.SelectionInference.TwoTimeTests.binomProb (m + 2) k p *
      (2 * (k : ℝ) * (((m + 2 : ℕ) : ℝ) - (k : ℝ)) /
        (((m + 2 : ℕ) : ℝ) * (((m + 2 : ℕ) : ℝ) - 1))))]
  rw [Finset.sum_range_succ']
  simp only [Nat.cast_zero, mul_zero, zero_mul, zero_div, add_zero]
  rw [Finset.sum_range_succ]
  have hlast_term' :
      Rhone.Statistics.SelectionInference.TwoTimeTests.binomProb (m + 2) (m + 1 + 1) p *
        (2 * ((m + 1 + 1 : ℕ) : ℝ) * (((m + 2 : ℕ) : ℝ) - ((m + 1 + 1 : ℕ) : ℝ)) /
          (((m + 2 : ℕ) : ℝ) * (((m + 2 : ℕ) : ℝ) - 1))) = 0 := by
    simp [Nat.add_assoc]
  rw [hlast_term', add_zero]
  have hterm : ∀ j ∈ Finset.range (m + 1),
      Rhone.Statistics.SelectionInference.TwoTimeTests.binomProb (m + 2) (j + 1) p *
        (2 * ((j + 1 : ℕ) : ℝ) * (((m + 2 : ℕ) : ℝ) - ((j + 1 : ℕ) : ℝ)) /
          (((m + 2 : ℕ) : ℝ) * (((m + 2 : ℕ) : ℝ) - 1))) =
      piPop p * Rhone.Statistics.SelectionInference.TwoTimeTests.binomProb m j p := by
    intro j hj
    have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hch1 : ((m + 2 : ℕ) : ℝ) * (Nat.choose (m + 1) j : ℝ) =
        (Nat.choose (m + 2) (j + 1) : ℝ) * ((j + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.add_one_mul_choose_eq (m + 1) j
    have hch2 : (Nat.choose (m + 1) (j + 1) : ℝ) * ((j + 1 : ℕ) : ℝ) =
        (Nat.choose (m + 1) j : ℝ) * ((m + 1 - j : ℕ) : ℝ) := by
      exact_mod_cast Nat.choose_succ_right_eq (m + 1) j
    have hch3 : ((m + 1 : ℕ) : ℝ) * (Nat.choose m j : ℝ) =
        (Nat.choose (m + 1) (j + 1) : ℝ) * ((j + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.add_one_mul_choose_eq m j
    have hsub_cast : ((m + 1 - j : ℕ) : ℝ) = (((m + 2 : ℕ) : ℝ) - ((j + 1 : ℕ) : ℝ)) := by
      have h1 : j ≤ m + 1 := by omega
      rw [Nat.cast_sub h1]
      push_cast
      ring
    have hchoose_prod :
        (Nat.choose (m + 2) (j + 1) : ℝ) * ((j + 1 : ℕ) : ℝ) *
          (((m + 2 : ℕ) : ℝ) - ((j + 1 : ℕ) : ℝ)) =
        ((m + 2 : ℕ) : ℝ) * (((m + 2 : ℕ) : ℝ) - 1) * (Nat.choose m j : ℝ) := by
      have hm1 : (((m + 2 : ℕ) : ℝ) - 1) = ((m + 1 : ℕ) : ℝ) := by
        push_cast
        ring
      rw [hm1, ← hsub_cast, ← hch1, mul_assoc, ← hch2, ← hch3]
      ring
    have hpow_sub : m + 2 - (j + 1) = (m - j) + 1 := by omega
    have hm2_ne : ((m + 2 : ℕ) : ℝ) ≠ 0 := by positivity
    have hm1_ne : (((m + 2 : ℕ) : ℝ) - 1) ≠ 0 := by
      have : (2 : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ m + 2)
      linarith
    unfold Rhone.Statistics.SelectionInference.TwoTimeTests.binomProb piPop
    rw [hpow_sub, pow_succ, pow_succ]
    field_simp [hm2_ne, hm1_ne]
    linear_combination p ^ j * p * (1 - p) ^ (m - j) * (1 - p) * hchoose_prod
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← Fin.sum_univ_eq_sum_range,
    Rhone.Statistics.SelectionInference.TwoTimeTests.sum_binomProb, mul_one]

theorem sum_binomProb_second_moment {n : ℕ} (hn : 2 ≤ n) (p : ℝ) :
    ∑ k : Fin (n + 1), Rhone.Statistics.SelectionInference.TwoTimeTests.binomProb n k.1 p * (sampleFreq n k) ^ 2 =
      p ^ 2 + p * (1 - p) / (n : ℝ) := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hn1 : (n : ℝ) - 1 ≠ 0 := by
    have h : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have h1 : ∑ k : Fin (n + 1), Rhone.Statistics.SelectionInference.TwoTimeTests.binomProb n k.1 p * sampleFreq n k = p := by
    have := Rhone.Statistics.SelectionInference.TwoTimeTests.sum_binomProb_first_moment (by omega : 1 ≤ n) p
    simpa [sampleFreq, mul_comm] using this
  have h2 := piHat_unbiased hn p
  have hpt : ∀ k : Fin (n + 1),
      Rhone.Statistics.SelectionInference.TwoTimeTests.binomProb n k.1 p * (sampleFreq n k) ^ 2 =
      Rhone.Statistics.SelectionInference.TwoTimeTests.binomProb n k.1 p * sampleFreq n k -
        (((n : ℝ) - 1) / (2 * (n : ℝ))) *
          (Rhone.Statistics.SelectionInference.TwoTimeTests.binomProb n k.1 p * piHat n k) := by
    intro k
    unfold sampleFreq piHat
    field_simp [hn0, hn1]
    ring
  simp_rw [hpt]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, h1, h2]
  unfold piPop
  field_simp [hn0]
  ring

theorem dXYHat_unbiased {nX nY : ℕ} (hnX : 1 ≤ nX) (hnY : 1 ≤ nY) (pX pY : ℝ) :
    ∑ kX : Fin (nX + 1), ∑ kY : Fin (nY + 1),
      Rhone.Statistics.SelectionInference.TwoTimeTests.binomProb nX kX.1 pX * Rhone.Statistics.SelectionInference.TwoTimeTests.binomProb nY kY.1 pY *
        dXYHat nX nY kX kY = dXYPop pX pY := by
  have hX1 : ∑ kX : Fin (nX + 1),
      Rhone.Statistics.SelectionInference.TwoTimeTests.binomProb nX kX.1 pX * sampleFreq nX kX = pX := by
    simpa [sampleFreq, mul_comm] using Rhone.Statistics.SelectionInference.TwoTimeTests.sum_binomProb_first_moment hnX pX
  have hX0 : ∑ kX : Fin (nX + 1),
      Rhone.Statistics.SelectionInference.TwoTimeTests.binomProb nX kX.1 pX * (1 - sampleFreq nX kX) = 1 - pX := by
    simpa [sampleFreq, mul_comm] using Rhone.Statistics.SelectionInference.TwoTimeTests.sum_binomProb_comp_moment hnX pX
  have hY1 : ∑ kY : Fin (nY + 1),
      Rhone.Statistics.SelectionInference.TwoTimeTests.binomProb nY kY.1 pY * sampleFreq nY kY = pY := by
    simpa [sampleFreq, mul_comm] using Rhone.Statistics.SelectionInference.TwoTimeTests.sum_binomProb_first_moment hnY pY
  have hY0 : ∑ kY : Fin (nY + 1),
      Rhone.Statistics.SelectionInference.TwoTimeTests.binomProb nY kY.1 pY * (1 - sampleFreq nY kY) = 1 - pY := by
    simpa [sampleFreq, mul_comm] using Rhone.Statistics.SelectionInference.TwoTimeTests.sum_binomProb_comp_moment hnY pY
  have hsplit : ∀ kX : Fin (nX + 1), ∀ kY : Fin (nY + 1),
      Rhone.Statistics.SelectionInference.TwoTimeTests.binomProb nX kX.1 pX * Rhone.Statistics.SelectionInference.TwoTimeTests.binomProb nY kY.1 pY *
        dXYHat nX nY kX kY =
      (Rhone.Statistics.SelectionInference.TwoTimeTests.binomProb nX kX.1 pX * sampleFreq nX kX) *
        (Rhone.Statistics.SelectionInference.TwoTimeTests.binomProb nY kY.1 pY * (1 - sampleFreq nY kY)) +
      (Rhone.Statistics.SelectionInference.TwoTimeTests.binomProb nX kX.1 pX * (1 - sampleFreq nX kX)) *
        (Rhone.Statistics.SelectionInference.TwoTimeTests.binomProb nY kY.1 pY * sampleFreq nY kY) := by
    intro kX kY
    unfold dXYHat
    ring
  simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum, hY0, hY1, ← Finset.sum_mul, hX1, hX0]
  rfl

theorem hudsonFstNumHat_unbiased {nX nY : ℕ} (hnX : 2 ≤ nX) (hnY : 2 ≤ nY) (pX pY : ℝ) :
    ∑ kX : Fin (nX + 1), ∑ kY : Fin (nY + 1),
      Rhone.Statistics.SelectionInference.TwoTimeTests.binomProb nX kX.1 pX * Rhone.Statistics.SelectionInference.TwoTimeTests.binomProb nY kY.1 pY *
        hudsonFstNumHat nX nY kX kY = hudsonFstNumPop pX pY := by
  have hsplit : ∀ kX : Fin (nX + 1), ∀ kY : Fin (nY + 1),
      Rhone.Statistics.SelectionInference.TwoTimeTests.binomProb nX kX.1 pX * Rhone.Statistics.SelectionInference.TwoTimeTests.binomProb nY kY.1 pY *
        hudsonFstNumHat nX nY kX kY =
      Rhone.Statistics.SelectionInference.TwoTimeTests.binomProb nX kX.1 pX * Rhone.Statistics.SelectionInference.TwoTimeTests.binomProb nY kY.1 pY *
        dXYHat nX nY kX kY -
      (1 / 2) * ((Rhone.Statistics.SelectionInference.TwoTimeTests.binomProb nX kX.1 pX * piHat nX kX) *
        Rhone.Statistics.SelectionInference.TwoTimeTests.binomProb nY kY.1 pY) -
      (1 / 2) * (Rhone.Statistics.SelectionInference.TwoTimeTests.binomProb nX kX.1 pX *
        (Rhone.Statistics.SelectionInference.TwoTimeTests.binomProb nY kY.1 pY * piHat nY kY)) := by
    intro kX kY
    rw [hudsonFstNumHat_eq_dXYHat_sub_piHat hnX hnY]
    ring
  simp_rw [hsplit, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [dXYHat_unbiased (by omega) (by omega) pX pY]
  have hpiX : ∑ kX : Fin (nX + 1),
      (Rhone.Statistics.SelectionInference.TwoTimeTests.binomProb nX kX.1 pX * piHat nX kX) *
        ∑ kY : Fin (nY + 1), Rhone.Statistics.SelectionInference.TwoTimeTests.binomProb nY kY.1 pY = piPop pX := by
    simp_rw [Rhone.Statistics.SelectionInference.TwoTimeTests.sum_binomProb, mul_one]
    exact piHat_unbiased hnX pX
  have hpiY : ∑ kX : Fin (nX + 1),
      Rhone.Statistics.SelectionInference.TwoTimeTests.binomProb nX kX.1 pX *
        ∑ kY : Fin (nY + 1), Rhone.Statistics.SelectionInference.TwoTimeTests.binomProb nY kY.1 pY * piHat nY kY = piPop pY := by
    simp_rw [piHat_unbiased hnY pY, ← Finset.sum_mul, Rhone.Statistics.SelectionInference.TwoTimeTests.sum_binomProb, one_mul]
  rw [hpiX, hpiY]
  have hda := daPop_eq_sq pX pY
  unfold daPop at hda
  unfold hudsonFstNumPop
  linarith

theorem daHat_unbiased {nX nY : ℕ} (hnX : 2 ≤ nX) (hnY : 2 ≤ nY) (pX pY : ℝ) :
    ∑ kX : Fin (nX + 1), ∑ kY : Fin (nY + 1),
      Rhone.Statistics.SelectionInference.TwoTimeTests.binomProb nX kX.1 pX * Rhone.Statistics.SelectionInference.TwoTimeTests.binomProb nY kY.1 pY *
        daHat nX nY kX kY = daPop pX pY := by
  rw [daPop_eq_sq]
  exact hudsonFstNumHat_unbiased hnX hnY pX pY

end UnbiasedFiniteSampleEstimators

section BhatiaRatioOfAverages

noncomputable def ratioOfAverages {L : ℕ} (N D : Fin L → ℝ) : ℝ :=
  (∑ ℓ, N ℓ) / (∑ ℓ, D ℓ)

noncomputable def averageOfRatios {L : ℕ} (N D : Fin L → ℝ) : ℝ :=
  (∑ ℓ, N ℓ / D ℓ) / (L : ℝ)

theorem ratioOfAverages_eq_const_fst {L : ℕ} (N D : Fin L → ℝ) (F : ℝ)
    (hF : ∀ ℓ, N ℓ = F * D ℓ) (hD : 0 < ∑ ℓ, D ℓ) :
    ratioOfAverages N D = F := by
  unfold ratioOfAverages
  simp_rw [hF, ← Finset.mul_sum]
  exact mul_div_cancel_right₀ F hD.ne'

theorem ratioOfAverages_recovers_expected_multilocus_fst {L : ℕ}
    (nX nY : Fin L → ℕ) (hnX : ∀ ℓ, 2 ≤ nX ℓ) (hnY : ∀ ℓ, 2 ≤ nY ℓ)
    (pX pY : Fin L → ℝ) :
    ratioOfAverages
      (fun ℓ => ∑ kX : Fin (nX ℓ + 1), ∑ kY : Fin (nY ℓ + 1),
        Rhone.Statistics.SelectionInference.TwoTimeTests.binomProb (nX ℓ) kX.1 (pX ℓ) *
          Rhone.Statistics.SelectionInference.TwoTimeTests.binomProb (nY ℓ) kY.1 (pY ℓ) *
          hudsonFstNumHat (nX ℓ) (nY ℓ) kX kY)
      (fun ℓ => ∑ kX : Fin (nX ℓ + 1), ∑ kY : Fin (nY ℓ + 1),
        Rhone.Statistics.SelectionInference.TwoTimeTests.binomProb (nX ℓ) kX.1 (pX ℓ) *
          Rhone.Statistics.SelectionInference.TwoTimeTests.binomProb (nY ℓ) kY.1 (pY ℓ) *
          hudsonFstDenHat (nX ℓ) (nY ℓ) kX kY) =
    ratioOfAverages (fun ℓ => hudsonFstNumPop (pX ℓ) (pY ℓ))
      (fun ℓ => hudsonFstDenPop (pX ℓ) (pY ℓ)) := by
  unfold ratioOfAverages hudsonFstDenHat hudsonFstDenPop
  congr 1
  · refine Finset.sum_congr rfl fun ℓ _ => ?_
    exact hudsonFstNumHat_unbiased (hnX ℓ) (hnY ℓ) (pX ℓ) (pY ℓ)
  · refine Finset.sum_congr rfl fun ℓ _ => ?_
    exact dXYHat_unbiased (by have := hnX ℓ; omega) (by have := hnY ℓ; omega) (pX ℓ) (pY ℓ)

theorem averageOfRatios_strictly_biased_witness :
    let pX : Fin 2 → ℝ := fun i => if i = 0 then 1 / 2 else 1 / 4
    let pY : Fin 2 → ℝ := fun i => if i = 0 then 1 / 2 else 0
    let N : Fin 2 → ℝ := fun ℓ => hudsonFstNumPop (pX ℓ) (pY ℓ)
    let D : Fin 2 → ℝ := fun ℓ => hudsonFstDenPop (pX ℓ) (pY ℓ)
    ratioOfAverages N D = 1 / 12 ∧
    averageOfRatios N D = 1 / 8 ∧
    ratioOfAverages N D ≠ averageOfRatios N D := by
  dsimp only
  unfold ratioOfAverages averageOfRatios hudsonFstNumPop hudsonFstDenPop dXYPop
  simp only [Fin.sum_univ_two, Fin.isValue, ↓reduceIte, Fin.one_eq_zero_iff, Nat.cast_ofNat]
  norm_num

end BhatiaRatioOfAverages

section CruickshankHahnConfounding

noncomputable def hudsonFstFromPiDXY (piAvg dXY : ℝ) : ℝ :=
  1 - piAvg / dXY

theorem hudsonFstPop_eq_fromPiDXY {pX pY : ℝ} (hd : dXYPop pX pY ≠ 0) :
    hudsonFstPop pX pY = hudsonFstFromPiDXY ((piPop pX + piPop pY) / 2) (dXYPop pX pY) :=
  hudsonFstPop_eq_one_sub_pi_div_dXY hd

theorem fst_strictAnti_in_piAvg_const_dXY {dXY : ℝ} (hd : 0 < dXY) :
    StrictAnti (fun piAvg => hudsonFstFromPiDXY piAvg dXY) := by
  intro a b hab
  unfold hudsonFstFromPiDXY
  have hdiv : a / dXY < b / dXY := div_lt_div_of_pos_right hab hd
  linarith

theorem fst_tendsto_one_as_pi_zero_const_dXY {dXY : ℝ} (hd : 0 < dXY) :
    Filter.Tendsto (fun piAvg => hudsonFstFromPiDXY piAvg dXY) (𝓝 0) (𝓝 1) := by
  have h0 : 1 - (0 : ℝ) / dXY = 1 := by
    field_simp [hd.ne']
    ring
  have h : Filter.Tendsto (fun piAvg : ℝ => 1 - piAvg / dXY) (𝓝 0) (𝓝 (1 - 0 / dXY)) :=
    tendsto_const_nhds.sub (tendsto_id.div_const dXY)
  rw [h0] at h
  exact h

theorem fst_inflated_by_low_pi_const_dXY :
    dXYPop (1 / 2) (1 / 2) = 1 / 2 ∧
    dXYPop (1 / 2) 0 = 1 / 2 ∧
    (piPop (1 / 2) + piPop 0) / 2 < (piPop (1 / 2) + piPop (1 / 2)) / 2 ∧
    hudsonFstPop (1 / 2) (1 / 2) = 0 ∧
    hudsonFstPop (1 / 2) 0 = 1 / 2 ∧
    hudsonFstPop (1 / 2) (1 / 2) < hudsonFstPop (1 / 2) 0 := by
  unfold hudsonFstPop hudsonFstNumPop hudsonFstDenPop dXYPop piPop
  norm_num

end CruickshankHahnConfounding

section PopulationBranchStatistic

noncomputable def reynoldsT (F : ℝ) : ℝ :=
  -Real.log (1 - F)

noncomputable def pbsA (F_AB F_AC F_BC : ℝ) : ℝ :=
  (reynoldsT F_AB + reynoldsT F_AC - reynoldsT F_BC) / 2

noncomputable def reynoldsTClamped (F : ℝ) : ℝ :=
  reynoldsT (max 0 F)

noncomputable def pbsAClamped (F_AB F_AC F_BC : ℝ) : ℝ :=
  (reynoldsTClamped F_AB + reynoldsTClamped F_AC - reynoldsTClamped F_BC) / 2

theorem reynoldsT_nonneg {F : ℝ} (h0 : 0 ≤ F) (h1 : F < 1) :
    0 ≤ reynoldsT F := by
  unfold reynoldsT
  have hlog : Real.log (1 - F) ≤ 0 := Real.log_nonpos (by linarith) (by linarith)
  linarith

theorem reynoldsT_max_zero_nonneg {F : ℝ} (h1 : F < 1) :
    0 ≤ reynoldsT (max 0 F) :=
  reynoldsT_nonneg (le_max_left 0 F) (max_lt zero_lt_one h1)

theorem reynoldsTClamped_eq_of_nonneg {F : ℝ} (h0 : 0 ≤ F) :
    reynoldsTClamped F = reynoldsT F := by
  unfold reynoldsTClamped
  rw [max_eq_right h0]

theorem pbsAClamped_eq_of_nonneg {F_AB F_AC F_BC : ℝ}
    (hAB : 0 ≤ F_AB) (hAC : 0 ≤ F_AC) (hBC : 0 ≤ F_BC) :
    pbsAClamped F_AB F_AC F_BC = pbsA F_AB F_AC F_BC := by
  unfold pbsAClamped pbsA
  rw [reynoldsTClamped_eq_of_nonneg hAB, reynoldsTClamped_eq_of_nonneg hAC,
    reynoldsTClamped_eq_of_nonneg hBC]

theorem reynoldsT_strictMono :
    StrictMonoOn reynoldsT (Set.Iio 1) := by
  intro a ha b hb hab
  unfold reynoldsT
  have hlt : Real.log (1 - b) < Real.log (1 - a) :=
    Real.log_lt_log (by linarith [Set.mem_Iio.mp hb]) (by linarith)
  linarith

theorem reynoldsT_strictMonoOn_Ico_zero_one :
    StrictMonoOn reynoldsT (Set.Ico 0 1) :=
  reynoldsT_strictMono.mono Set.Ico_subset_Iio_self

theorem reynoldsT_exp_neg_eq {F : ℝ} (h1 : F < 1) :
    Real.exp (-reynoldsT F) = 1 - F := by
  unfold reynoldsT
  rw [neg_neg, Real.exp_log (sub_pos.mpr h1)]

theorem reynoldsT_tendsto_atTop_of_fixation :
    Tendsto reynoldsT (nhdsWithin 1 (Set.Iio 1)) atTop := by
  have hsub : Tendsto (fun F : ℝ => 1 - F) (nhdsWithin 1 (Set.Iio 1))
      (nhdsWithin 0 {0}ᶜ) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hcont : Tendsto (fun F : ℝ => 1 - F) (𝓝 (1 : ℝ)) (𝓝 (1 - 1)) :=
        tendsto_const_nhds.sub tendsto_id
      rw [sub_self] at hcont
      exact hcont.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with F hF
      exact (sub_pos.mpr hF).ne'
  have hlog : Tendsto (fun F : ℝ => Real.log (1 - F)) (nhdsWithin 1 (Set.Iio 1)) atBot :=
    Real.tendsto_log_nhdsNE_zero.comp hsub
  exact tendsto_neg_atBot_atTop.comp hlog

theorem pbsA_well_defined_lt_one {F_AB F_AC F_BC : ℝ}
    (hAB : F_AB < 1) (hAC : F_AC < 1) (hBC : F_BC < 1) :
    Real.exp (-2 * pbsA F_AB F_AC F_BC) = (1 - F_AB) * (1 - F_AC) / (1 - F_BC) ∧
    (0 ≤ F_AC → F_BC ≤ F_AB → 0 ≤ pbsA F_AB F_AC F_BC) := by
  constructor
  · have hexp : -2 * pbsA F_AB F_AC F_BC =
        (-reynoldsT F_AB) + (-reynoldsT F_AC) - (-reynoldsT F_BC) := by
      unfold pbsA
      ring
    rw [hexp, Real.exp_sub, Real.exp_add, reynoldsT_exp_neg_eq hAB,
      reynoldsT_exp_neg_eq hAC, reynoldsT_exp_neg_eq hBC]
  · intro hAC0 hle
    have hAC_nonneg : 0 ≤ reynoldsT F_AC := reynoldsT_nonneg hAC0 hAC
    have hBC_le_AB : reynoldsT F_BC ≤ reynoldsT F_AB :=
      reynoldsT_strictMono.monotoneOn hBC hAB hle
    unfold pbsA
    linarith

theorem pbsA_tendsto_atTop_of_fixation_AB (F_AC F_BC : ℝ) :
    Tendsto (fun F_AB => pbsA F_AB F_AC F_BC) (nhdsWithin 1 (Set.Iio 1)) atTop := by
  have h1 : Tendsto (fun F_AB => reynoldsT F_AB + (reynoldsT F_AC - reynoldsT F_BC))
      (nhdsWithin 1 (Set.Iio 1)) atTop :=
    reynoldsT_tendsto_atTop_of_fixation.atTop_add tendsto_const_nhds
  have h2 : Tendsto
      (fun F_AB => (reynoldsT F_AB + (reynoldsT F_AC - reynoldsT F_BC)) / (2 : ℝ))
      (nhdsWithin 1 (Set.Iio 1)) atTop :=
    h1.atTop_div_const (by norm_num)
  refine h2.congr fun F_AB => ?_
  unfold pbsA
  ring

theorem reynoldsT_of_exp_drift (t : ℝ) :
    reynoldsT (1 - Real.exp (-t)) = t := by
  unfold reynoldsT
  simp [Real.log_exp]

theorem pbsA_eq_branchA_on_tree (tA tB tC : ℝ) :
    pbsA (1 - Real.exp (-(tA + tB))) (1 - Real.exp (-(tA + tC)))
      (1 - Real.exp (-(tB + tC))) = tA := by
  unfold pbsA
  rw [reynoldsT_of_exp_drift, reynoldsT_of_exp_drift, reynoldsT_of_exp_drift]
  ring

theorem pbsA_nonneg_on_tree {tA tB tC : ℝ} (htA : 0 ≤ tA) :
    0 ≤ pbsA (1 - Real.exp (-(tA + tB))) (1 - Real.exp (-(tA + tC)))
      (1 - Real.exp (-(tB + tC))) := by
  rw [pbsA_eq_branchA_on_tree]
  exact htA

theorem pbsA_strictMono_in_branchA (tB tC : ℝ) :
    StrictMono (fun tA =>
      pbsA (1 - Real.exp (-(tA + tB))) (1 - Real.exp (-(tA + tC)))
        (1 - Real.exp (-(tB + tC)))) := by
  intro t1 t2 hlt
  simp only [pbsA_eq_branchA_on_tree]
  exact hlt

theorem pbsA_selection_boost (tA tB tC δ : ℝ) :
    pbsA (1 - Real.exp (-((tA + δ) + tB))) (1 - Real.exp (-((tA + δ) + tC)))
      (1 - Real.exp (-(tB + tC))) =
    pbsA (1 - Real.exp (-(tA + tB))) (1 - Real.exp (-(tA + tC)))
      (1 - Real.exp (-(tB + tC))) + δ := by
  simp only [pbsA_eq_branchA_on_tree]

theorem reynoldsT_firstOrder_hasDerivAt :
    HasDerivAt reynoldsT 1 0 := by
  have hd1 : HasDerivAt (fun s : ℝ => 1 - s) (-1) 0 := by
    simpa using (hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_sub (hasDerivAt_id' (0 : ℝ))
  have hdlog : HasDerivAt (fun s : ℝ => -Real.log (1 - s)) (-(-1 / (1 - (0 : ℝ)))) 0 :=
    (hd1.log (by norm_num)).neg
  have hEq : -(-1 / (1 - (0 : ℝ))) = 1 := by norm_num
  rw [hEq] at hdlog
  exact hdlog

theorem pbsA_smallDrift_linearization (d_AB d_AC d_BC : ℝ) :
    HasDerivAt (fun ε => pbsA (ε * d_AB) (ε * d_AC) (ε * d_BC))
      ((d_AB + d_AC - d_BC) / 2) 0 := by
  have hcomp : ∀ d : ℝ, HasDerivAt (fun ε => reynoldsT (ε * d)) d 0 := by
    intro d
    have hmul : HasDerivAt (fun ε : ℝ => ε * d) d 0 := by
      simpa using (hasDerivAt_id' (0 : ℝ)).mul_const d
    have h0 : HasDerivAt reynoldsT 1 ((0 : ℝ) * d) := by
      simpa using reynoldsT_firstOrder_hasDerivAt
    have h1 := h0.comp (0 : ℝ) hmul
    rw [one_mul] at h1
    exact h1
  have hcomb := (((hcomp d_AB).fun_add (hcomp d_AC)).fun_sub (hcomp d_BC)).div_const (2 : ℝ)
  exact hcomb

theorem f3_eq_half_f2_branch_proxy (pA pB pC : ℝ) :
    (hudsonFstNumPop pA pB + hudsonFstNumPop pA pC - hudsonFstNumPop pB pC) / 2 =
      (pA - pB) * (pA - pC) := by
  unfold hudsonFstNumPop
  ring

theorem hudsonFstPop_branch_linear_eq_branchProxy_div {pA pB pC d : ℝ} (hd : d ≠ 0)
    (hdAB : dXYPop pA pB = d) (hdAC : dXYPop pA pC = d) (hdBC : dXYPop pB pC = d) :
    (hudsonFstPop pA pB + hudsonFstPop pA pC - hudsonFstPop pB pC) / 2 =
      (pA - pB) * (pA - pC) / d := by
  unfold hudsonFstPop hudsonFstNumPop hudsonFstDenPop
  rw [hdAB, hdAC, hdBC]
  field_simp [hd]
  ring

theorem pbsA_smallDrift_hudsonFst_hasDerivAt (pA pB pC : ℝ) :
    HasDerivAt
      (fun ε => pbsA (ε * hudsonFstPop pA pB) (ε * hudsonFstPop pA pC)
        (ε * hudsonFstPop pB pC))
      ((hudsonFstPop pA pB + hudsonFstPop pA pC - hudsonFstPop pB pC) / 2) 0 ∧
    Tendsto
      (fun ε => pbsA (ε * hudsonFstPop pA pB) (ε * hudsonFstPop pA pC)
        (ε * hudsonFstPop pB pC) / ε)
      (nhdsWithin 0 {0}ᶜ)
      (𝓝 ((hudsonFstPop pA pB + hudsonFstPop pA pC - hudsonFstPop pB pC) / 2)) := by
  have hd := pbsA_smallDrift_linearization
    (hudsonFstPop pA pB) (hudsonFstPop pA pC) (hudsonFstPop pB pC)
  refine ⟨hd, ?_⟩
  have hslope := hasDerivAt_iff_tendsto_slope_zero.mp hd
  refine hslope.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε _
  simp [pbsA, reynoldsT, smul_eq_mul, div_eq_inv_mul]

theorem pbsA_smallDrift_matches_branchProxy {pA pB pC d : ℝ} (hd : 0 < d)
    (hdAB : dXYPop pA pB = d) (hdAC : dXYPop pA pC = d) (hdBC : dXYPop pB pC = d) :
    HasDerivAt
      (fun ε => pbsA (ε * hudsonFstPop pA pB) (ε * hudsonFstPop pA pC)
        (ε * hudsonFstPop pB pC))
      ((pA - pB) * (pA - pC) / d) 0 ∧
    Tendsto
      (fun ε => pbsA (ε * hudsonFstPop pA pB) (ε * hudsonFstPop pA pC)
        (ε * hudsonFstPop pB pC) / ε)
      (nhdsWithin 0 {0}ᶜ) (𝓝 ((pA - pB) * (pA - pC) / d)) := by
  rw [← hudsonFstPop_branch_linear_eq_branchProxy_div hd.ne' hdAB hdAC hdBC]
  exact pbsA_smallDrift_hudsonFst_hasDerivAt pA pB pC

end PopulationBranchStatistic

section RationalBallEnclosures

def evalHudsonFstRat (numI denI : RatInterval) (hden : 0 < denI.lo) : RatInterval :=
  numI.divPos denI hden

theorem evalHudsonFstRat_mem {numI denI : RatInterval} (hden : 0 < denI.lo) {num den : ℝ}
    (hnum : numI.containsReal num) (hden_mem : denI.containsReal den) :
    (evalHudsonFstRat numI denI hden).containsReal (num / den) :=
  RatInterval.divPos_mem hden hnum hden_mem

theorem evalHudsonFstRat_pop_mem {numI denI : RatInterval} (hden : 0 < denI.lo) {pX pY : ℝ}
    (hnum : numI.containsReal (hudsonFstNumPop pX pY))
    (hden_mem : denI.containsReal (hudsonFstDenPop pX pY)) :
    (evalHudsonFstRat numI denI hden).containsReal (hudsonFstPop pX pY) :=
  evalHudsonFstRat_mem hden hnum hden_mem

theorem reynoldsT_ge_quad {F : ℝ} (h0 : 0 ≤ F) (h1 : F < 1) :
    F + F ^ 2 / 2 ≤ reynoldsT F := by
  let g : ℝ → ℝ := fun t => -Real.log (1 - t) - (t + t ^ 2 / 2)
  let g' : ℝ → ℝ := fun t => t ^ 2 / (1 - t)
  have hg_deriv : ∀ t : ℝ, t < 1 → HasDerivAt g (g' t) t := by
    intro t ht
    have h1t : (1 - t : ℝ) ≠ 0 := by linarith
    have hd1 : HasDerivAt (fun s : ℝ => 1 - s) (-1) t := by
      simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id' t)
    have hdlog : HasDerivAt (fun s : ℝ => -Real.log (1 - s)) (-(-1 / (1 - t))) t :=
      (hd1.log h1t).neg
    have hdsq : HasDerivAt (fun s : ℝ => s ^ 2 / 2) (2 * t / 2) t := by
      simpa [pow_one] using (hasDerivAt_pow 2 t).div_const (2 : ℝ)
    have hdpoly : HasDerivAt (fun s : ℝ => s + s ^ 2 / 2) (1 + 2 * t / 2) t :=
      (hasDerivAt_id' t).fun_add hdsq
    have hsub := hdlog.fun_sub hdpoly
    have hEq : -(-1 / (1 - t)) - (1 + 2 * t / 2) = g' t := by
      dsimp only [g']
      field_simp [h1t]
      ring
    rwa [hEq] at hsub
  have hg0 : g 0 = 0 := by simp [g]
  rcases eq_or_lt_of_le h0 with rfl | hpos
  · simp [reynoldsT]
  · have hcont : ContinuousOn g (Set.Icc 0 F) := fun t ht =>
      (hg_deriv t (lt_of_le_of_lt ht.2 h1)).continuousAt.continuousWithinAt
    have hdiff : ∀ t ∈ Set.Ioo 0 F, HasDerivAt g (g' t) t := fun t ht =>
      hg_deriv t (lt_trans ht.2 h1)
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g g' hpos hcont hdiff
    have hc_ge : 0 ≤ g' c := by
      dsimp only [g']
      exact div_nonneg (sq_nonneg c) (by linarith [hc.2])
    have hdiv_ge : 0 ≤ (g F - g 0) / (F - 0) := by rwa [← hslope]
    have hnum : 0 ≤ g F - g 0 := (div_nonneg_iff.mp hdiv_ge).elim
      (fun h => h.1) (fun h => by linarith [h.2])
    have hgF : 0 ≤ g F := by linarith [hg0]
    dsimp only [g] at hgF
    unfold reynoldsT
    linarith

theorem reynoldsT_le_ratio {F : ℝ} (h1 : F < 1) :
    reynoldsT F ≤ F / (1 - F) := by
  have h1F : 0 < 1 - F := sub_pos.mpr h1
  have hlog := Real.log_le_sub_one_of_pos (div_pos one_pos h1F)
  have hlhs : Real.log (1 / (1 - F)) = reynoldsT F := by
    rw [one_div, Real.log_inv]
    rfl
  have hrhs : 1 / (1 - F) - 1 = F / (1 - F) := by
    field_simp [h1F.ne']
    ring
  linarith

def evalReynoldsTRat (FI : RatInterval) (h1 : FI.hi < 1) : RatInterval where
  lo := max 0 FI.lo + (max 0 FI.lo) ^ 2 / 2
  hi := max 0 FI.hi / (1 - max 0 FI.hi)
  valid := by
    have hlo0 : (0 : ℚ) ≤ max 0 FI.lo := le_max_left 0 FI.lo
    have hlo_le : max 0 FI.lo ≤ max 0 FI.hi := max_le_max_left 0 FI.valid
    have hhi0 : (0 : ℚ) ≤ max 0 FI.hi := le_max_left 0 FI.hi
    have hhi1 : max 0 FI.hi < 1 := max_lt zero_lt_one h1
    have h1hi : 0 < 1 - max 0 FI.hi := sub_pos.mpr hhi1
    rw [le_div_iff₀ h1hi]
    have hstep1 : max 0 FI.lo + (max 0 FI.lo) ^ 2 / 2 ≤ max 0 FI.hi + (max 0 FI.hi) ^ 2 / 2 := by
      nlinarith
    have hstep2 : (max 0 FI.hi + (max 0 FI.hi) ^ 2 / 2) * (1 - max 0 FI.hi) ≤ max 0 FI.hi := by
      have hsq : 0 ≤ (max 0 FI.hi) ^ 2 * (1 + max 0 FI.hi) := by nlinarith
      nlinarith
    nlinarith

theorem evalReynoldsTRat_mem {FI : RatInterval} (h1 : FI.hi < 1) {F : ℝ}
    (hF : FI.containsReal F) :
    (evalReynoldsTRat FI h1).containsReal (reynoldsTClamped F) := by
  have hlo_le : ((max 0 FI.lo : ℚ) : ℝ) ≤ max 0 F := by
    rw [Rat.cast_max, Rat.cast_zero]
    exact max_le_max_left 0 hF.1
  have hle_hi : max 0 F ≤ ((max 0 FI.hi : ℚ) : ℝ) := by
    rw [Rat.cast_max, Rat.cast_zero]
    exact max_le_max_left 0 hF.2
  have hlo0 : (0 : ℝ) ≤ ((max 0 FI.lo : ℚ) : ℝ) := Rat.cast_nonneg.mpr (le_max_left 0 FI.lo)
  have hhi1 : ((max 0 FI.hi : ℚ) : ℝ) < 1 := by
    exact_mod_cast (max_lt zero_lt_one h1)
  have hF0 : 0 ≤ max 0 F := le_max_left 0 F
  have hF1 : max 0 F < 1 := lt_of_le_of_lt hle_hi hhi1
  constructor
  · simp only [evalReynoldsTRat, Rat.cast_add, Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat]
    have hq :
        ((max 0 FI.lo : ℚ) : ℝ) + ((max 0 FI.lo : ℚ) : ℝ) ^ 2 / 2 ≤
          max 0 F + (max 0 F) ^ 2 / 2 := by
      nlinarith
    exact hq.trans (reynoldsT_ge_quad hF0 hF1)
  · simp only [evalReynoldsTRat, Rat.cast_div, Rat.cast_sub, Rat.cast_one]
    have h1F : 0 < 1 - max 0 F := sub_pos.mpr hF1
    have h1hi : 0 < 1 - ((max 0 FI.hi : ℚ) : ℝ) := sub_pos.mpr hhi1
    have hmono :
        max 0 F / (1 - max 0 F) ≤
          ((max 0 FI.hi : ℚ) : ℝ) / (1 - ((max 0 FI.hi : ℚ) : ℝ)) := by
      rw [div_le_div_iff₀ h1F h1hi]
      nlinarith
    exact (reynoldsT_le_ratio hF1).trans hmono

theorem evalReynoldsTRat_mem_of_nonneg {FI : RatInterval} (h1 : FI.hi < 1) {F : ℝ}
    (hF0 : 0 ≤ F) (hF : FI.containsReal F) :
    (evalReynoldsTRat FI h1).containsReal (reynoldsT F) := by
  simpa [reynoldsTClamped_eq_of_nonneg hF0] using evalReynoldsTRat_mem h1 hF

def evalPbsARat (F_AB F_AC F_BC : RatInterval)
    (hAB1 : F_AB.hi < 1) (hAC1 : F_AC.hi < 1) (hBC1 : F_BC.hi < 1) : RatInterval :=
  RatInterval.scale (1 / 2)
    (((evalReynoldsTRat F_AB hAB1).add (evalReynoldsTRat F_AC hAC1)).sub
      (evalReynoldsTRat F_BC hBC1))

theorem evalPbsARat_mem {F_AB F_AC F_BC : RatInterval}
    (hAB1 : F_AB.hi < 1) (hAC1 : F_AC.hi < 1) (hBC1 : F_BC.hi < 1)
    {fAB fAC fBC : ℝ}
    (hfAB : F_AB.containsReal fAB) (hfAC : F_AC.containsReal fAC) (hfBC : F_BC.containsReal fBC) :
    (evalPbsARat F_AB F_AC F_BC hAB1 hAC1 hBC1).containsReal (pbsAClamped fAB fAC fBC) := by
  have h1 := evalReynoldsTRat_mem hAB1 hfAB
  have h2 := evalReynoldsTRat_mem hAC1 hfAC
  have h3 := evalReynoldsTRat_mem hBC1 hfBC
  have hcomb := RatInterval.scale_mem (1 / 2)
    (RatInterval.sub_mem (RatInterval.add_mem h1 h2) h3)
  have heq :
      (((1 / 2 : ℚ) : ℝ) *
        (reynoldsTClamped fAB + reynoldsTClamped fAC - reynoldsTClamped fBC)) =
      pbsAClamped fAB fAC fBC := by
    unfold pbsAClamped
    push_cast
    ring
  rw [← heq]
  exact hcomb

theorem evalPbsARat_mem_of_nonneg {F_AB F_AC F_BC : RatInterval}
    (hAB1 : F_AB.hi < 1) (hAC1 : F_AC.hi < 1) (hBC1 : F_BC.hi < 1)
    {fAB fAC fBC : ℝ}
    (hAB0 : 0 ≤ fAB) (hAC0 : 0 ≤ fAC) (hBC0 : 0 ≤ fBC)
    (hfAB : F_AB.containsReal fAB) (hfAC : F_AC.containsReal fAC) (hfBC : F_BC.containsReal fBC) :
    (evalPbsARat F_AB F_AC F_BC hAB1 hAC1 hBC1).containsReal (pbsA fAB fAC fBC) := by
  simpa [pbsAClamped_eq_of_nonneg hAB0 hAC0 hBC0] using
    evalPbsARat_mem hAB1 hAC1 hBC1 hfAB hfAC hfBC

end RationalBallEnclosures

section PbsBettingTest

abbrev ThreePopObs (nA nB nC : ℕ) := Fin (nA + 1) × Fin (nB + 1) × Fin (nC + 1)

noncomputable def pbsBranchProxy (nA nB nC : ℕ) (obs : ThreePopObs nA nB nC) : ℝ :=
  (sampleFreq nA obs.1 - sampleFreq nB obs.2.1) *
    (sampleFreq nA obs.1 - sampleFreq nC obs.2.2) -
  sampleFreq nA obs.1 * (1 - sampleFreq nA obs.1) / ((nA : ℝ) - 1)

noncomputable def pbsExcessScore (nA nB nC : ℕ) (v0 : ℝ) (obs : ThreePopObs nA nB nC) : ℝ :=
  (pbsBranchProxy nA nB nC obs - v0) / 2

lemma sampleFreq_mem_Icc {n : ℕ} (hn : 1 ≤ n) (k : Fin (n + 1)) :
    0 ≤ sampleFreq n k ∧ sampleFreq n k ≤ 1 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  unfold sampleFreq
  refine ⟨div_nonneg (Nat.cast_nonneg _) hn_pos.le, ?_⟩
  rw [div_le_one hn_pos]
  exact_mod_cast Nat.le_of_lt_succ k.2

theorem pbsBranchProxy_unbiased {nA nB nC : ℕ} (hnA : 2 ≤ nA) (hnB : 1 ≤ nB) (hnC : 1 ≤ nC)
    (pA pB pC : ℝ) :
    ∑ kA : Fin (nA + 1), ∑ kB : Fin (nB + 1), ∑ kC : Fin (nC + 1),
      Rhone.Statistics.SelectionInference.TwoTimeTests.binomProb nA kA.1 pA * Rhone.Statistics.SelectionInference.TwoTimeTests.binomProb nB kB.1 pB *
        Rhone.Statistics.SelectionInference.TwoTimeTests.binomProb nC kC.1 pC *
        pbsBranchProxy nA nB nC (kA, kB, kC) =
      (pA - pB) * (pA - pC) := by
  have hnA0 : (nA : ℝ) ≠ 0 := by exact_mod_cast (by omega : nA ≠ 0)
  have hnA1 : (nA : ℝ) - 1 ≠ 0 := by
    have h : (2 : ℝ) ≤ (nA : ℝ) := by exact_mod_cast hnA
    linarith
  have hA1 : ∑ kA : Fin (nA + 1),
      Rhone.Statistics.SelectionInference.TwoTimeTests.binomProb nA kA.1 pA * sampleFreq nA kA = pA := by
    simpa [sampleFreq, mul_comm] using
      Rhone.Statistics.SelectionInference.TwoTimeTests.sum_binomProb_first_moment (by omega : 1 ≤ nA) pA
  have hB1 : ∑ kB : Fin (nB + 1),
      Rhone.Statistics.SelectionInference.TwoTimeTests.binomProb nB kB.1 pB * sampleFreq nB kB = pB := by
    simpa [sampleFreq, mul_comm] using Rhone.Statistics.SelectionInference.TwoTimeTests.sum_binomProb_first_moment hnB pB
  have hC1 : ∑ kC : Fin (nC + 1),
      Rhone.Statistics.SelectionInference.TwoTimeTests.binomProb nC kC.1 pC * sampleFreq nC kC = pC := by
    simpa [sampleFreq, mul_comm] using Rhone.Statistics.SelectionInference.TwoTimeTests.sum_binomProb_first_moment hnC pC
  have hAsq : ∑ kA : Fin (nA + 1),
      Rhone.Statistics.SelectionInference.TwoTimeTests.binomProb nA kA.1 pA *
        ((sampleFreq nA kA) ^ 2 -
          sampleFreq nA kA * (1 - sampleFreq nA kA) / ((nA : ℝ) - 1)) = pA ^ 2 := by
    have hpt : ∀ kA : Fin (nA + 1),
        Rhone.Statistics.SelectionInference.TwoTimeTests.binomProb nA kA.1 pA *
          ((sampleFreq nA kA) ^ 2 -
            sampleFreq nA kA * (1 - sampleFreq nA kA) / ((nA : ℝ) - 1)) =
        Rhone.Statistics.SelectionInference.TwoTimeTests.binomProb nA kA.1 pA * sampleFreq nA kA -
          (1 / 2) * (Rhone.Statistics.SelectionInference.TwoTimeTests.binomProb nA kA.1 pA * piHat nA kA) := by
      intro kA
      unfold sampleFreq piHat
      field_simp [hnA0, hnA1]
      ring
    simp_rw [hpt]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hA1, piHat_unbiased hnA pA]
    unfold piPop
    ring
  have hfact : ∀ (fA : Fin (nA + 1) → ℝ) (fB : Fin (nB + 1) → ℝ) (fC : Fin (nC + 1) → ℝ),
      ∑ kA : Fin (nA + 1), ∑ kB : Fin (nB + 1), ∑ kC : Fin (nC + 1),
        fA kA * fB kB * fC kC =
      (∑ kA : Fin (nA + 1), fA kA) * (∑ kB : Fin (nB + 1), fB kB) *
        (∑ kC : Fin (nC + 1), fC kC) := by
    intro fA fB fC
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_mul]
  have hsplit : ∀ kA : Fin (nA + 1), ∀ kB : Fin (nB + 1), ∀ kC : Fin (nC + 1),
      Rhone.Statistics.SelectionInference.TwoTimeTests.binomProb nA kA.1 pA * Rhone.Statistics.SelectionInference.TwoTimeTests.binomProb nB kB.1 pB *
        Rhone.Statistics.SelectionInference.TwoTimeTests.binomProb nC kC.1 pC * pbsBranchProxy nA nB nC (kA, kB, kC) =
      (Rhone.Statistics.SelectionInference.TwoTimeTests.binomProb nA kA.1 pA *
        ((sampleFreq nA kA) ^ 2 -
          sampleFreq nA kA * (1 - sampleFreq nA kA) / ((nA : ℝ) - 1))) *
        Rhone.Statistics.SelectionInference.TwoTimeTests.binomProb nB kB.1 pB * Rhone.Statistics.SelectionInference.TwoTimeTests.binomProb nC kC.1 pC -
      (Rhone.Statistics.SelectionInference.TwoTimeTests.binomProb nA kA.1 pA * sampleFreq nA kA) *
        (Rhone.Statistics.SelectionInference.TwoTimeTests.binomProb nB kB.1 pB * sampleFreq nB kB) *
        Rhone.Statistics.SelectionInference.TwoTimeTests.binomProb nC kC.1 pC -
      (Rhone.Statistics.SelectionInference.TwoTimeTests.binomProb nA kA.1 pA * sampleFreq nA kA) *
        Rhone.Statistics.SelectionInference.TwoTimeTests.binomProb nB kB.1 pB *
        (Rhone.Statistics.SelectionInference.TwoTimeTests.binomProb nC kC.1 pC * sampleFreq nC kC) +
      Rhone.Statistics.SelectionInference.TwoTimeTests.binomProb nA kA.1 pA *
        (Rhone.Statistics.SelectionInference.TwoTimeTests.binomProb nB kB.1 pB * sampleFreq nB kB) *
        (Rhone.Statistics.SelectionInference.TwoTimeTests.binomProb nC kC.1 pC * sampleFreq nC kC) := by
    intro kA kB kC
    unfold pbsBranchProxy
    ring
  simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_sub_distrib, hfact,
    Rhone.Statistics.SelectionInference.TwoTimeTests.sum_binomProb, hAsq, hA1, hB1, hC1]
  ring

noncomputable def threePopBinomLaw (nA nB nC : ℕ) (pA pB pC : ℝ)
    (hpA : pA ∈ Set.Icc (0 : ℝ) 1) (hpB : pB ∈ Set.Icc (0 : ℝ) 1)
    (hpC : pC ∈ Set.Icc (0 : ℝ) 1) : Law (ThreePopObs nA nB nC) where
  mass obs :=
    Rhone.Statistics.SelectionInference.TwoTimeTests.binomProb nA obs.1.1 pA *
      Rhone.Statistics.SelectionInference.TwoTimeTests.binomProb nB obs.2.1.1 pB *
      Rhone.Statistics.SelectionInference.TwoTimeTests.binomProb nC obs.2.2.1 pC
  nonneg obs := by
    have hA := binomProb_nonneg (n := nA) (i := obs.1.1) hpA.1 hpA.2
    have hB := binomProb_nonneg (n := nB) (i := obs.2.1.1) hpB.1 hpB.2
    have hC := binomProb_nonneg (n := nC) (i := obs.2.2.1) hpC.1 hpC.2
    positivity
  total := by
    simp_rw [Fintype.sum_prod_type]
    have hstep :
        ∑ kA : Fin (nA + 1), ∑ kB : Fin (nB + 1), ∑ kC : Fin (nC + 1),
          Rhone.Statistics.SelectionInference.TwoTimeTests.binomProb nA kA.1 pA *
            Rhone.Statistics.SelectionInference.TwoTimeTests.binomProb nB kB.1 pB *
            Rhone.Statistics.SelectionInference.TwoTimeTests.binomProb nC kC.1 pC =
        (∑ kA : Fin (nA + 1), Rhone.Statistics.SelectionInference.TwoTimeTests.binomProb nA kA.1 pA) *
          (∑ kB : Fin (nB + 1), Rhone.Statistics.SelectionInference.TwoTimeTests.binomProb nB kB.1 pB) *
          (∑ kC : Fin (nC + 1), Rhone.Statistics.SelectionInference.TwoTimeTests.binomProb nC kC.1 pC) := by
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_mul]
    rw [hstep, Rhone.Statistics.SelectionInference.TwoTimeTests.sum_binomProb, Rhone.Statistics.SelectionInference.TwoTimeTests.sum_binomProb,
      Rhone.Statistics.SelectionInference.TwoTimeTests.sum_binomProb]
    ring

theorem rejection_pbsBranchProxy_threePopBinomLaw {nA nB nC : ℕ}
    (hnA : 2 ≤ nA) (hnB : 1 ≤ nB) (hnC : 1 ≤ nC)
    (pA pB pC : ℝ)
    (hpA : pA ∈ Set.Icc (0 : ℝ) 1) (hpB : pB ∈ Set.Icc (0 : ℝ) 1)
    (hpC : pC ∈ Set.Icc (0 : ℝ) 1) :
    rejection (threePopBinomLaw nA nB nC pA pB pC hpA hpB hpC)
      (pbsBranchProxy nA nB nC) = (pA - pB) * (pA - pC) := by
  unfold rejection threePopBinomLaw
  simp_rw [Fintype.sum_prod_type]
  exact pbsBranchProxy_unbiased hnA hnB hnC pA pB pC

theorem pbsBranchProxy_zero_at_neutral_zero_branch {nA nB nC : ℕ}
    (hnA : 2 ≤ nA) (hnB : 1 ≤ nB) (hnC : 1 ≤ nC)
    {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    rejection (threePopBinomLaw nA nB nC p p p hp hp hp)
      (pbsBranchProxy nA nB nC) = 0 := by
  rw [rejection_pbsBranchProxy_threePopBinomLaw hnA hnB hnC p p p hp hp hp]
  ring

theorem abs_pbsExcessScore_le_one {nA nB nC : ℕ} (hnA : 2 ≤ nA) (hnB : 1 ≤ nB) (hnC : 1 ≤ nC)
    {v0 : ℝ} (hv0 : 0 ≤ v0) (hv1 : v0 ≤ 1) (obs : ThreePopObs nA nB nC) :
    |pbsExcessScore nA nB nC v0 obs| ≤ 1 := by
  have hA := sampleFreq_mem_Icc (by omega : 1 ≤ nA) obs.1
  have hB := sampleFreq_mem_Icc hnB obs.2.1
  have hC := sampleFreq_mem_Icc hnC obs.2.2
  set pA := sampleFreq nA obs.1
  set pB := sampleFreq nB obs.2.1
  set pC := sampleFreq nC obs.2.2
  have hnA1 : (1 : ℝ) ≤ (nA : ℝ) - 1 := by
    have h : (2 : ℝ) ≤ (nA : ℝ) := by exact_mod_cast hnA
    linarith
  have hvar0 : 0 ≤ pA * (1 - pA) := by nlinarith
  have hvar_le : pA * (1 - pA) ≤ 1 / 4 := by nlinarith [sq_nonneg (pA - 1 / 2)]
  have hcorr0 : 0 ≤ pA * (1 - pA) / ((nA : ℝ) - 1) := div_nonneg hvar0 (by linarith)
  have hcorr_le : pA * (1 - pA) / ((nA : ℝ) - 1) ≤ pA * (1 - pA) :=
    div_le_self hvar0 hnA1
  have hprod_le : (pA - pB) * (pA - pC) ≤ 1 := by
    have hAB : |pA - pB| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    have hAC : |pA - pC| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    have hmul : |(pA - pB) * (pA - pC)| ≤ 1 := by
      rw [abs_mul]
      calc
        |pA - pB| * |pA - pC| ≤ 1 * 1 := mul_le_mul hAB hAC (abs_nonneg _) (by norm_num)
        _ = 1 := mul_one 1
    exact (abs_le.mp hmul).2
  have hprod_ge : -(pA * (1 - pA)) ≤ (pA - pB) * (pA - pC) := by
    rcases le_total pA pB with hAB | hBA <;> rcases le_total pA pC with hAC | hCA
    · nlinarith
    · nlinarith
    · nlinarith
    · nlinarith
  have hproxy_hi : pbsBranchProxy nA nB nC obs ≤ 1 := by
    change (pA - pB) * (pA - pC) - pA * (1 - pA) / ((nA : ℝ) - 1) ≤ 1
    linarith
  have hproxy_lo : -(1 / 2 : ℝ) ≤ pbsBranchProxy nA nB nC obs := by
    change -(1 / 2 : ℝ) ≤ (pA - pB) * (pA - pC) - pA * (1 - pA) / ((nA : ℝ) - 1)
    linarith
  unfold pbsExcessScore
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem rejection_pbsExcessScore {nA nB nC : ℕ} (Q : Law (ThreePopObs nA nB nC)) (v0 : ℝ) :
    rejection Q (pbsExcessScore nA nB nC v0) =
      (rejection Q (pbsBranchProxy nA nB nC) - v0) / 2 := by
  have hfun : pbsExcessScore nA nB nC v0 =
      fun obs => -(v0 / 2) + (1 / 2) * pbsBranchProxy nA nB nC obs := by
    funext obs
    unfold pbsExcessScore
    ring
  rw [hfun, rejection_const_add_mul]
  ring

noncomputable def pbsBettingProcess (nA nB nC : ℕ) (v0 lam : ℝ) :
    ℕ → (ℕ → ThreePopObs nA nB nC) → ℝ :=
  bettingProcess (pbsExcessScore nA nB nC v0) lam

noncomputable def pbsBettingTestSupermartingale {nA nB nC : ℕ}
    (hnA : 2 ≤ nA) (hnB : 1 ≤ nB) (hnC : 1 ≤ nC)
    (Q : Law (ThreePopObs nA nB nC)) {v0 lam : ℝ}
    (hv0 : 0 ≤ v0) (hv1 : v0 ≤ 1) (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (hnull : rejection Q (pbsBranchProxy nA nB nC) ≤ v0) :
    TestSupermartingale (coordFiltration (ThreePopObs nA nB nC)) (iidStreamMeasure Q) :=
  bettingProcess_testSupermartingale Q (pbsExcessScore nA nB nC v0) lam
    (fun obs => one_add_mul_nonneg_of_abs_le_one (abs_le.mpr ⟨by linarith, hlam1⟩)
      (abs_pbsExcessScore_le_one hnA hnB hnC hv0 hv1 obs))
    (by
      rw [rejection_pbsExcessScore]
      exact mul_nonpos_of_nonneg_of_nonpos hlam0 (by linarith))

noncomputable def pbsBettingFiniteEValue {nA nB nC : ℕ}
    (hnA : 2 ≤ nA) (hnB : 1 ≤ nB) (hnC : 1 ≤ nC)
    (Q : Law (ThreePopObs nA nB nC)) {v0 lam : ℝ}
    (hv0 : 0 ≤ v0) (hv1 : v0 ≤ 1) (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (hnull : rejection Q (pbsBranchProxy nA nB nC) ≤ v0) (L : ℕ) :
    FiniteEValue (iid Q L) :=
  bettingProcess_finiteEValue Q (pbsExcessScore nA nB nC v0) lam L
    (fun obs => one_add_mul_nonneg_of_abs_le_one (abs_le.mpr ⟨by linarith, hlam1⟩)
      (abs_pbsExcessScore_le_one hnA hnB hnC hv0 hv1 obs))
    (by
      rw [rejection_pbsExcessScore]
      exact mul_nonpos_of_nonneg_of_nonpos hlam0 (by linarith))

theorem pbsBetting_composite_null_valid {nA nB nC : ℕ}
    (hnA : 2 ≤ nA) (hnB : 1 ≤ nB) (hnC : 1 ≤ nC)
    (Q : Law (ThreePopObs nA nB nC)) {v0 lam : ℝ}
    (hv0 : 0 ≤ v0) (hv1 : v0 ≤ 1) (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (hnull : rejection Q (pbsBranchProxy nA nB nC) ≤ v0) :
    (∀ {α : ℝ}, 0 < α →
      (iidStreamMeasure Q).real
        {ω | ∃ t : ℕ, 1 / α ≤ pbsBettingProcess nA nB nC v0 lam t ω} ≤ α) ∧
    (∀ (τ : (ℕ → ThreePopObs nA nB nC) → ℕ) {α : ℝ}, 0 < α →
      (iidStreamMeasure Q).real
        {ω | 1 / α ≤ pbsBettingProcess nA nB nC v0 lam (τ ω) ω} ≤ α) ∧
    (∀ L : ℕ,
      rejection (iid Q L) (bettingFiniteVal (pbsExcessScore nA nB nC v0) lam L) ≤ 1) := by
  let M := pbsBettingTestSupermartingale hnA hnB hnC Q hv0 hv1 hlam0 hlam1 hnull
  refine ⟨fun {_α} hα => supermartingale_anytime_ville M hα,
    fun τ {_α} hα => supermartingale_anytime_ville_stopped M τ hα, fun L => ?_⟩
  exact (pbsBettingFiniteEValue hnA hnB hnC Q hv0 hv1 hlam0 hlam1 hnull L).expect_le_one

theorem pbsBetting_neutral_zero_branch_valid {nA nB nC : ℕ}
    (hnA : 2 ≤ nA) (hnB : 1 ≤ nB) (hnC : 1 ≤ nC)
    {p lam : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) :
    let Q := threePopBinomLaw nA nB nC p p p hp hp hp
    (∀ {α : ℝ}, 0 < α →
      (iidStreamMeasure Q).real
        {ω | ∃ t : ℕ, 1 / α ≤ pbsBettingProcess nA nB nC 0 lam t ω} ≤ α) ∧
    (∀ (τ : (ℕ → ThreePopObs nA nB nC) → ℕ) {α : ℝ}, 0 < α →
      (iidStreamMeasure Q).real
        {ω | 1 / α ≤ pbsBettingProcess nA nB nC 0 lam (τ ω) ω} ≤ α) ∧
    (∀ L : ℕ,
      rejection (iid Q L) (bettingFiniteVal (pbsExcessScore nA nB nC 0) lam L) ≤ 1) :=
  pbsBetting_composite_null_valid hnA hnB hnC
    (threePopBinomLaw nA nB nC p p p hp hp hp)
    le_rfl zero_le_one hlam0 hlam1
    (le_of_eq (pbsBranchProxy_zero_at_neutral_zero_branch hnA hnB hnC hp))

theorem pbsBetting_pos_log_growth_selection {nA nB nC : ℕ}
    (hnA : 2 ≤ nA) (hnB : 1 ≤ nB) (hnC : 1 ≤ nC)
    (Q : Law (ThreePopObs nA nB nC)) {v0 : ℝ}
    (hv0 : 0 ≤ v0) (hv1 : v0 ≤ 1)
    (hsel : v0 < rejection Q (pbsBranchProxy nA nB nC)) :
    let μ := rejection Q (pbsExcessScore nA nB nC v0)
    let lam := μ / 2
    0 < μ ∧ 0 < lam ∧ lam ≤ 1 ∧
    (∀ obs, 0 < 1 + lam * pbsExcessScore nA nB nC v0 obs) ∧
    0 < μ ^ 2 / 4 ∧
    μ ^ 2 / 4 ≤ rejection Q (fun obs => Real.log (1 + lam * pbsExcessScore nA nB nC v0 obs)) ∧
    ∀ L : ℕ, (L : ℝ) * (μ ^ 2 / 4) ≤
      rejection (iid Q L)
        (fun ω => Real.log (bettingFiniteVal (pbsExcessScore nA nB nC v0) lam L ω)) := by
  intro μ lam
  have hμ_pos : 0 < μ := by
    dsimp only [μ]
    rw [rejection_pbsExcessScore]
    linarith
  have hZ : ∀ obs, |pbsExcessScore nA nB nC v0 obs| ≤ 1 :=
    abs_pbsExcessScore_le_one hnA hnB hnC hv0 hv1
  have hkelly := bettingProcess_kelly_log_growth Q hZ hμ_pos.ne'
  have hμ_le : μ ≤ 1 := (abs_le.mp (abs_rejection_le_one Q hZ)).2
  have hlam_pos : 0 < lam := by dsimp only [lam]; linarith
  have hlam_le : lam ≤ 1 := by dsimp only [lam]; linarith
  exact ⟨hμ_pos, hlam_pos, hlam_le, fun obs => (hkelly.1 obs).2,
    hkelly.2.1, hkelly.2.2.1, hkelly.2.2.2⟩

def pbsExcessScoreRat (nA nB nC : ℕ) (v0 : ℚ) (obs : ThreePopObs nA nB nC) : ℚ :=
  let pA : ℚ := (obs.1.1 : ℚ) / (nA : ℚ)
  let pB : ℚ := (obs.2.1.1 : ℚ) / (nB : ℚ)
  let pC : ℚ := (obs.2.2.1 : ℚ) / (nC : ℚ)
  ((pA - pB) * (pA - pC) - pA * (1 - pA) / ((nA : ℚ) - 1) - v0) / 2

def evalPbsBettingRat (nA nB nC : ℕ) (v0 lam : ℚ) (obs : List (ThreePopObs nA nB nC)) :
    RatInterval :=
  evalBettingWealthRat
    (obs.map fun o => (lam, RatInterval.point (pbsExcessScoreRat nA nB nC v0 o)))

theorem pbsExcessScoreRat_cast (nA nB nC : ℕ) (v0 : ℚ) (obs : ThreePopObs nA nB nC) :
    (pbsExcessScoreRat nA nB nC v0 obs : ℝ) = pbsExcessScore nA nB nC (v0 : ℝ) obs := by
  unfold pbsExcessScoreRat pbsExcessScore pbsBranchProxy sampleFreq
  push_cast
  rfl

theorem evalPbsBettingRat_ofFn_mem {L : ℕ} (nA nB nC : ℕ) (v0 lam : ℚ)
    (obs : Fin L → ThreePopObs nA nB nC) :
    (evalPbsBettingRat nA nB nC v0 lam (List.ofFn obs)).containsReal
      (bettingFiniteVal (pbsExcessScore nA nB nC (v0 : ℝ)) (lam : ℝ) L obs) := by
  unfold evalPbsBettingRat bettingFiniteVal
  rw [List.map_ofFn]
  simpa [Function.comp_def, pbsExcessScoreRat_cast] using
    evalBettingWealthRat_ofFn_mem
      (fun t => (lam, RatInterval.point (pbsExcessScoreRat nA nB nC v0 (obs t))))
      (fun t => (pbsExcessScoreRat nA nB nC v0 (obs t) : ℝ))
      (fun t => RatInterval.point_mem (pbsExcessScoreRat nA nB nC v0 (obs t)))

theorem pbsBetting_computable_ball_confidence_set_sound {nA nB nC L : ℕ}
    (hnA : 2 ≤ nA) (hnB : 1 ≤ nB) (hnC : 1 ≤ nC)
    (P : Law (Fin L → ThreePopObs nA nB nC)) (Q : Law (ThreePopObs nA nB nC))
    {v0 lam α δ : ℚ} (hv0 : 0 ≤ v0) (hv1 : v0 ≤ 1)
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) (hα : 0 ≤ α)
    (hnull : rejection Q (pbsBranchProxy nA nB nC) ≤ (v0 : ℝ))
    (hTV : totalVariation P (iid Q L) ≤ (δ : ℝ)) :
    1 - (α : ℝ) ≤ probability P (fun obs =>
      decideConfidenceSetMembershipRat α δ (evalPbsBettingRat nA nB nC v0 lam (List.ofFn obs)) = true) ∧
    probability P (fun obs =>
      decideConfidenceSetRejectionRat α δ (evalPbsBettingRat nA nB nC v0 lam (List.ofFn obs)) = true) ≤
      (α : ℝ) := by
  let E : Unit → (Fin L → ThreePopObs nA nB nC) → ℝ :=
    fun _ => bettingFiniteVal (pbsExcessScore nA nB nC (v0 : ℝ)) (lam : ℝ) L
  let B : Unit → (Fin L → ThreePopObs nA nB nC) → RatInterval :=
    fun _ obs => evalPbsBettingRat nA nB nC v0 lam (List.ofFn obs)
  let hev := pbsBettingFiniteEValue hnA hnB hnC Q
    (Rat.cast_nonneg.mpr hv0) (by exact_mod_cast hv1)
    (Rat.cast_nonneg.mpr hlam0) (by exact_mod_cast hlam1) hnull L
  exact computable_ball_confidence_set_sound E B P (iid Q L) (θ := ())
    (fun obs => evalPbsBettingRat_ofFn_mem nA nB nC v0 lam obs)
    hev.nonneg hev.expect_le_one hα hTV

end PbsBettingTest

section KernelVerifiedWitnesses

theorem witness_reynoldsT_straddling_zero :
    let B := evalReynoldsTRat ⟨-1 / 10, 1 / 10, by norm_num⟩ (by norm_num)
    B.lo = 0 ∧ B.hi = 1 / 9 ∧ (0 : ℚ) ≤ B.lo := by
  decide +kernel

theorem witness_pbs_ball_positive :
    (0 : ℚ) < (evalPbsARat
      ⟨3 / 5, 13 / 20, by norm_num⟩
      ⟨3 / 5, 13 / 20, by norm_num⟩
      ⟨1 / 20, 1 / 10, by norm_num⟩
      (by norm_num) (by norm_num) (by norm_num)).lo := by
  decide +kernel

theorem witness_pbs_betting_rejects_neutral :
    decideConfidenceSetRejectionRat (1 / 20) (1 / 100)
      (evalPbsBettingRat 10 10 10 0 1
        [ (⟨8, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩),
          (⟨9, by decide⟩, ⟨2, by decide⟩, ⟨1, by decide⟩),
          (⟨7, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩),
          (⟨10, by decide⟩, ⟨3, by decide⟩, ⟨1, by decide⟩),
          (⟨6, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩),
          (⟨9, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩),
          (⟨8, by decide⟩, ⟨0, by decide⟩, ⟨2, by decide⟩),
          (⟨10, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩),
          (⟨7, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩),
          (⟨9, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩),
          (⟨8, by decide⟩, ⟨2, by decide⟩, ⟨1, by decide⟩),
          (⟨9, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩),
          (⟨7, by decide⟩, ⟨0, by decide⟩, ⟨2, by decide⟩),
          (⟨9, by decide⟩, ⟨2, by decide⟩, ⟨0, by decide⟩),
          (⟨8, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩) ]) = true := by
  decide +kernel

end KernelVerifiedWitnesses

end Rhone.Statistics.Differentiation.Divergence
