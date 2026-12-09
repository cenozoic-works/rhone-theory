/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.ARG.BiallelicThreeSampleAgreement

/-! # Agreement of the selected two-site pair observation at any sample size -/

@[expose] public section

namespace Rhone.Coalescent.BiallelicObservation

open Finset MeasureTheory IntervalProcess SmcPrime
open scoped NNReal ENNReal

variable {N : ℕ}

abbrev BiallelicPattern (n : ℕ) := (Fin n → Fin 2) × (Fin n → Fin 2)

def selectedPairObservation (i j k l : Fin N) (w : BiallelicPattern N) :
    BiallelicPattern 2 :=
  (w.1 ∘ selectedPairLabels i j, w.2 ∘ selectedPairLabels k l)

private noncomputable def observationMass (i j k l : Fin N) (p : BiallelicPattern N → ℝ)
    (w : BiallelicPattern 2) : ℝ :=
  ∑ z, (if selectedPairObservation i j k l z = w then 1 else 0) * p z

private theorem pairLabels_injective {i j : Fin N} (hij : i ≠ j) :
    Function.Injective (selectedPairLabels i j) := by
  intro u v h
  fin_cases u <;> fin_cases v
  · rfl
  · exact (hij h).elim
  · exact (hij h.symm).elim
  · rfl

private theorem observationMass_moment (i j k l : Fin N) (hij : i ≠ j) (hkl : k ≠ l)
    (p : BiallelicPattern N → ℝ) (A B : Finset (Fin 2)) :
    twoSiteMoment (observationMass i j k l p) A B =
      twoSiteMoment p (A.image (selectedPairLabels i j)) (B.image (selectedPairLabels k l)) := by
  classical
  unfold twoSiteMoment observationMass
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro z _
  simp only [ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single (selectedPairObservation i j k l z)]
  · simp only [ite_true, selectedPairObservation, subsetSign,
      Finset.prod_image (pairLabels_injective hij).injOn,
      Finset.prod_image (pairLabels_injective hkl).injOn, Function.comp_apply]
  · intro w _ hw
    exact ite_eq_right (Ne.symm hw)
  · simp

theorem fullARGBiallelicMass_joint_pair_moment_eq_qProb {R : ℝ} (hR : 0 ≤ R)
    (x y : GenomicProbe) (hxy : x < y) (a b : ℝ≥0) (ha : 0 < a) (hb : 0 < b)
    {i j k l : Fin N} (hij : i ≠ j) (hkl : k ≠ l) :
    twoSiteMoment (fullARGBiallelicMass R x y a b) {i,j} {k,l} =
      twoSiteMoment (qProbBiallelicMass (a : ℝ) (b : ℝ)
        (R * ((y.val : ℝ) - (x.val : ℝ)))) {i,j} {k,l} := by
  have hρ : 0 ≤ R * ((y.val : ℝ) - (x.val : ℝ)) :=
    mul_nonneg hR (sub_nonneg.mpr (Rat.cast_le.mpr hxy.le))
  rw [fullARGBiallelicMass_joint_pair_moment R hR x y a b hij hkl,
    fullARG_joint_sampledPair_laplace R hR x y hxy hij hkl a b a.coe_nonneg b.coe_nonneg,
    qProbBiallelicMass_joint_pair_moment (by exact_mod_cast ha) (by exact_mod_cast hb) hρ hij hkl]

theorem fullARGBiallelicMass_selected_pair_pattern_eq_qProb {R : ℝ} (hR : 0 ≤ R)
    (x y : GenomicProbe) (hxy : x < y) (a b : ℝ≥0) (ha : 0 < a) (hb : 0 < b)
    {i j k l : Fin N} (hij : i ≠ j) (hkl : k ≠ l) (w : BiallelicPattern 2) :
    (∑ z, (if selectedPairObservation i j k l z = w then 1 else 0) *
      fullARGBiallelicMass R x y a b z) =
    ∑ z, (if selectedPairObservation i j k l z = w then 1 else 0) *
      qProbBiallelicMass (a : ℝ) (b : ℝ) (R * ((y.val : ℝ) - (x.val : ℝ))) z := by
  classical
  let ρ := R * ((y.val : ℝ) - (x.val : ℝ))
  let p := fullARGBiallelicMass (N := N) R x y a b
  let q := qProbBiallelicMass (N := N) (a : ℝ) (b : ℝ) ρ
  have hρ : 0 ≤ ρ := mul_nonneg hR (sub_nonneg.mpr (Rat.cast_le.mpr hxy.le))
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  change observationMass i j k l p w = observationMass i j k l q w
  apply mul_left_cancel₀ (show (2 : ℝ) ^ 2 * (2 : ℝ) ^ 2 ≠ 0 by norm_num)
  rw [← twoSiteMoment_inversion (observationMass i j k l p) w,
    ← twoSiteMoment_inversion (observationMass i j k l q) w]
  refine Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun B _ => ?_
  rw [observationMass_moment i j k l hij hkl, observationMass_moment i j k l hij hkl]
  congr 1
  let U := A.image (selectedPairLabels i j)
  let V := B.image (selectedPairLabels k l)
  change twoSiteMoment p U V = twoSiteMoment q U V
  have hU : U.card ≤ 2 := Finset.card_image_le.trans (Finset.card_le_univ _)
  have hV : V.card ≤ 2 := Finset.card_image_le.trans (Finset.card_le_univ _)
  by_cases h₁ : U.card = 1
  · rw [fullARGBiallelicMass_odd_moment R x y a b U V (Or.inl (by simp [h₁])),
      qProbBiallelicMass_odd_moment ha' hb' hρ U V (Or.inl (by simp [h₁]))]
  by_cases h₂ : V.card = 1
  · rw [fullARGBiallelicMass_odd_moment R x y a b U V (Or.inr (by simp [h₂])),
      qProbBiallelicMass_odd_moment ha' hb' hρ U V (Or.inr (by simp [h₂]))]
  have hu : U = ∅ ∨ U.card = 2 := by
    by_cases h : U.card = 2
    · exact Or.inr h
    · exact Or.inl (Finset.card_eq_zero.mp (by omega))
  have hv : V = ∅ ∨ V.card = 2 := by
    by_cases h : V.card = 2
    · exact Or.inr h
    · exact Or.inl (Finset.card_eq_zero.mp (by omega))
  rcases hu with hu | hu <;> rcases hv with hv | hv
  · rw [hu, hv, fullARGBiallelicMass_empty_moment, qProbBiallelicMass_empty_moment _ ha' hb' hρ]
  · obtain ⟨r,s,hrs,he⟩ := Finset.card_eq_two.mp hv
    rw [hu, he, fullARGBiallelicMass_right_pair_moment R hR x y a b hrs,
      qProbBiallelicMass_right_pair_moment ha' hb' hρ hrs]
  · obtain ⟨r,s,hrs,he⟩ := Finset.card_eq_two.mp hu
    rw [hv, he, fullARGBiallelicMass_left_pair_moment R hR x y a b hrs,
      qProbBiallelicMass_left_pair_moment ha' hb' hρ hrs]
  · obtain ⟨r,s,hrs,he⟩ := Finset.card_eq_two.mp hu
    obtain ⟨t,u,htu,he'⟩ := Finset.card_eq_two.mp hv
    rw [he, he']
    exact fullARGBiallelicMass_joint_pair_moment_eq_qProb hR x y hxy a b ha hb hrs htu

open Rhone.Probability SmcBound in
theorem smcPrime_selected_pair_qProb_atom_tv {R : ℝ} (hR : 0 ≤ R)
    (x y : GenomicProbe) (hxy : x < y) (a b : ℝ≥0) (ha : 0 < a) (hb : 0 < b)
    {i j k l : Fin N} (hij : i ≠ j) (hkl : k ≠ l) (w : BiallelicPattern 2) :
    |((smcPrimeGenealogyLaw N R).bind (twoProbePIMObservationKernel x y
         (PMF.uniformOfFintype (Fin 2)) (PMF.uniformOfFintype (Fin 2)) a b)).real
      (selectedPairObservation i j k l ⁻¹' {w}) -
      (∑ z, (if selectedPairObservation i j k l z = w then 1 else 0) *
        qProbBiallelicMass (a : ℝ) (b : ℝ) (R * ((y.val : ℝ) - (x.val : ℝ))) z)| ≤
      min 1 (R ^ 2 * quadraticCoefficient (N - 1)) := by
  classical
  let π := PMF.uniformOfFintype (Fin 2)
  let K := twoProbePIMObservationKernel (N := N) x y π π a b
  let U := (fullARGGenealogyLaw N R).bind K
  let V := (smcPrimeGenealogyLaw N R).bind K
  let E := selectedPairObservation i j k l ⁻¹' {w}
  let := twoProbePIMObservationKernel_isMarkov (N := N) x y π π a b
  have hN : 1 ≤ N := Nat.succ_le_of_lt (Nat.zero_lt_of_lt i.isLt)
  have hTv := twoProbePIMObservation_ARG_smcPrime_tv x y hN R hR π π a b
  have hm := (eventTV_le_iff U V _).mp hTv E MeasurableSet.of_discrete
  have hEq : U.real E = ∑ z, (if selectedPairObservation i j k l z = w then 1 else 0) *
      fullARGBiallelicMass R x y a b z := by
    have hE : E = ↑(Finset.univ.filter fun z => selectedPairObservation i j k l z = w) := by
      ext z
      simp [E]
    rw [hE, ← sum_measureReal_singleton, Finset.sum_filter]
    exact Finset.sum_congr rfl fun z _ => by
      change (if selectedPairObservation i j k l z = w then U.real {z} else 0) = _
      by_cases h : selectedPairObservation i j k l z = w
      · simp only [h, ite_true, one_mul]
        rfl
      · simp only [h, ite_false, zero_mul]
  change |V.real E - _| ≤ _
  rw [← fullARGBiallelicMass_selected_pair_pattern_eq_qProb hR x y hxy a b ha hb hij hkl w, ← hEq,
    abs_sub_comm]
  have hnonneg := (doubleBound_nonneg R hR (N - 1)).trans (doubleBound_le_min R hR (N - 1))
  exact (ENNReal.ofReal_le_ofReal_iff hnonneg).mp hm

open Rhone.Probability SmcBound in
theorem smcPrime_three_qProb_atom_tv {R : ℝ} (hR : 0 ≤ R)
    (x y : GenomicProbe) (hxy : x < y) (a b : ℝ≥0) (ha : 0 < a) (hb : 0 < b)
    (w : BiallelicPattern 3) :
    |((smcPrimeGenealogyLaw 3 R).bind (twoProbePIMObservationKernel x y
         (PMF.uniformOfFintype (Fin 2)) (PMF.uniformOfFintype (Fin 2)) a b)).real {w} -
      qProbBiallelicMass (a : ℝ) (b : ℝ) (R * ((y.val : ℝ) - (x.val : ℝ))) w| ≤
      min 1 (R ^ 2 * quadraticCoefficient 2) := by
  let π := PMF.uniformOfFintype (Fin 2)
  let K := twoProbePIMObservationKernel (N := 3) x y π π a b
  let U := (fullARGGenealogyLaw 3 R).bind K
  let V := (smcPrimeGenealogyLaw 3 R).bind K
  let := twoProbePIMObservationKernel_isMarkov (N := 3) x y π π a b
  have hTv := twoProbePIMObservation_ARG_smcPrime_tv x y (N := 3) (by omega) R hR π π a b
  have hm := (eventTV_le_iff U V _).mp hTv {w} (measurableSet_singleton w)
  change |V.real {w} - _| ≤ _
  rw [← fullARGBiallelicMass_three_eq_qProb R hR x y hxy a b ha hb]
  change |V.real {w} - U.real {w}| ≤ _
  rw [abs_sub_comm]
  have hnonneg := (doubleBound_nonneg R hR 2).trans (doubleBound_le_min R hR 2)
  exact (ENNReal.ofReal_le_ofReal_iff hnonneg).mp hm

end Rhone.Coalescent.BiallelicObservation
