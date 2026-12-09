/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.ARG.SelectedJointClockCriterion
public import Rhone.Coalescent.ARG.SelectedPairClockPath

/-! # Exact three-sample biallelic two-site observation law -/

@[expose] public section

namespace Rhone.Coalescent.IntervalProcess

open Finset IntervalCounts SelectedPairClockState
open Rhone.MarkovChain.ClosedForms MeasureTheory
open scoped ENNReal

private theorem selectedClockInitial_overlap {N : ℕ} (i j k l : Fin N) :
    selectedPairOverlap (fun v => (selectedPairLabels i j v).val)
      (fun v => (selectedPairLabels k l v).val) =
      (({i,j} : Finset (Fin N)) ∩ {k,l}).card := by
  have hset (u v : Fin N) :
      selectedCarrierIds (fun s => (selectedPairLabels u v s).val) =
        ({u,v} : Finset (Fin N)).image Fin.val := by
    simp [selectedCarrierIds_pair, selectedPairLabels, Finset.image_insert, Finset.image_singleton]
  unfold selectedPairOverlap
  rw [hset, hset, ← Finset.image_inter _ _ Fin.val_injective,
    Finset.card_image_of_injective _ Fin.val_injective]

private theorem selectedClockInitial_card {N : ℕ} (i j : Fin N) (hij : i ≠ j) :
    (selectedCarrierIds (fun v => (selectedPairLabels i j v).val)).card = 2 := by
  have h : i.val ≠ j.val := fun he => hij (Fin.ext he)
  simp [selectedCarrierIds_pair, selectedPairLabels, Finset.card_insert_of_notMem, h]

theorem fullARG_joint_sampledPair_laplace {N : ℕ} (R : ℝ) (hR : 0 ≤ R)
    (x y : GenomicProbe) (hxy : x < y) {i j k l : Fin N} (hij : i ≠ j) (hkl : k ≠ l)
    (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (∫ g : Genealogy N, Real.exp (-(a * (g x i j).toReal + b * (g y k l).toReal))
      ∂fullARGGenealogyLaw N R) =
      (1 + a)⁻¹ * (1 + b)⁻¹ + kappa a b (R * ((y.val : ℝ) - (x.val : ℝ)))
        (({i,j} : Finset (Fin N)) ∩ {k,l}).card := by
  let ρ := R * ((y.val : ℝ) - (x.val : ℝ))
  have hρ : 0 ≤ ρ := mul_nonneg hR (sub_nonneg.mpr (Rat.cast_le.mpr hxy.le))
  let ψ := selectedPairClockPotential a b ρ hρ
  let S : Finset (Fin N) := {i,j}
  let T : Finset (Fin N) := {k,l}
  have hA : S.card = 2 := by simp [S, hij, Finset.card_insert_of_notMem]
  have hB : T.card = 2 := by simp [T, hkl, Finset.card_insert_of_notMem]
  have hI : (S ∩ T).card ≤ 2 := by
    rw [← hA]
    exact Finset.card_le_card Finset.inter_subset_left
  have hp : ψ (selectedPairClockState (fun v => (selectedPairLabels i j v).val)
        (fun v => (selectedPairLabels k l v).val)) =
      (1+a)⁻¹ * (1+b)⁻¹ + kappa a b ρ (S ∩ T).card := by
    unfold selectedPairClockState
    rw [selectedClockInitial_card i j hij, selectedClockInitial_card k l hkl,
      selectedClockInitial_overlap]
    change ψ (if 2 = 2 then (if 2 = 2 then
      (if (S ∩ T).card = 0 then disjoint else
         if (S ∩ T).card = 1 then oneShared else twoShared) else leftOnly)
      else if 2 = 2 then rightOnly else done) = _
    interval_cases hc : (S ∩ T).card
    · simpa [hc, ψ, selectedPairClockPotential] using twoLocus_disjoint_pair_countPsi ρ hρ ha hb
    · simpa [hc, ψ, selectedPairClockPotential] using twoLocus_crossed_pair_countPsi ρ hρ ha hb
    · simpa [hc, ψ, selectedPairClockPotential] using twoLocus_pair_countPsi ρ hρ ha hb
  have hl := fullARG_joint_sampledPair_laplace_eq_potential N R hR x y hxy i j k l a b ha hb
  dsimp only at hl
  have hnon : 0 ≤ (1 + a)⁻¹ * (1 + b)⁻¹ + kappa a b ρ (S ∩ T).card := by
    rw [← hp]
    exact (selectedPairClockPotential_mem ha hb hρ _).1
  let F (g : Genealogy N) := Real.exp (-(a * (g x i j).toReal + b * (g y k l).toReal))
  have hev (q : GenomicProbe) (u v : Fin N) : Measurable (fun g : Genealogy N => g q u v) :=
    (measurable_pi_apply v).comp ((measurable_pi_apply u).comp (measurable_pi_apply q))
  have hFm : Measurable F :=
    Real.measurable_exp.comp (((ENNReal.measurable_toReal.comp (hev x i j)).const_mul a).add
      ((ENNReal.measurable_toReal.comp (hev y k l)).const_mul b)).neg
  have hFi : Integrable F (fullARGGenealogyLaw N R) :=
    Integrable.of_bound hFm.aestronglyMeasurable 1 (ae_of_all _ fun g => by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))
  change (∫ g, F g ∂fullARGGenealogyLaw N R) = _
  apply (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun _ => (Real.exp_pos _).le) hnon).mp
  rw [ofReal_integral_eq_lintegral_ofReal hFi (ae_of_all _ fun _ => (Real.exp_pos _).le)]
  exact hl.trans (congrArg ENNReal.ofReal hp)

theorem fullARG_joint_sampledPair_laplace_three (R : ℝ) (hR : 0 ≤ R)
    (x y : GenomicProbe) (hxy : x < y) {i j k l : Fin 3} (hij : i ≠ j) (hkl : k ≠ l)
    (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (∫ g : Genealogy 3, Real.exp (-(a * (g x i j).toReal + b * (g y k l).toReal))
      ∂fullARGGenealogyLaw 3 R) =
      (1 + a)⁻¹ * (1 + b)⁻¹ + kappa a b (R * ((y.val : ℝ) - (x.val : ℝ)))
        (({i,j} : Finset (Fin 3)) ∩ {k,l}).card :=
  fullARG_joint_sampledPair_laplace R hR x y hxy hij hkl a b ha hb

end Rhone.Coalescent.IntervalProcess

namespace Rhone.Coalescent.BiallelicObservation

open IntervalProcess
open scoped NNReal

theorem fullARGBiallelicMass_three_eq_qProb (R : ℝ) (hR : 0 ≤ R)
    (x y : GenomicProbe) (hxy : x < y) (a b : ℝ≥0) (ha : 0 < a) (hb : 0 < b) :
    fullARGBiallelicMass (N := 3) R x y a b =
      qProbBiallelicMass (a : ℝ) (b : ℝ) (R * ((y.val : ℝ) - (x.val : ℝ))) := by
  have hρ : 0 ≤ R * ((y.val : ℝ) - (x.val : ℝ)) :=
    mul_nonneg hR (sub_nonneg.mpr (Rat.cast_le.mpr hxy.le))
  apply (fullARGBiallelicMass_three_eq_qProb_iff_joint_pair_laplace R hR x y a b ha hb hρ).mpr
  intro i j k l hij hkl
  exact fullARG_joint_sampledPair_laplace_three R hR x y hxy hij hkl a b a.coe_nonneg b.coe_nonneg

end Rhone.Coalescent.BiallelicObservation
