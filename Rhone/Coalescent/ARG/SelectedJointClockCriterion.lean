/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.ARG.JointPairMoment
public import Rhone.Coalescent.TypedSampling.SelectedBiallelicJointSampling

/-! # Three-sample agreement is equivalent to the selected clock transforms -/

@[expose] public section

namespace Rhone.Coalescent.BiallelicObservation

open MeasureTheory IntervalProcess SmcPrime Rhone.MarkovChain.ClosedForms
open scoped NNReal

theorem fullARGBiallelicMass_three_eq_qProb_iff_joint_pair_laplace (R : ℝ)
    (hR : 0 ≤ R) (x y : GenomicProbe) (a b : ℝ≥0)
    {ρ : ℝ} (ha : 0 < a) (hb : 0 < b) (hρ : 0 ≤ ρ) :
    fullARGBiallelicMass (N := 3) R x y a b = qProbBiallelicMass (a : ℝ) (b : ℝ) ρ ↔
      ∀ i j k l : Fin 3, i ≠ j → k ≠ l →
        (∫ g : Genealogy 3, Real.exp (-((a : ℝ) * (g x i j).toReal +
          (b : ℝ) * (g y k l).toReal)) ∂fullARGGenealogyLaw 3 R) =
        (1 + (a : ℝ))⁻¹ * (1 + (b : ℝ))⁻¹ +
          kappa (a : ℝ) (b : ℝ) ρ (({i,j} : Finset (Fin 3)) ∩ {k,l}).card := by
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  constructor
  · intro h i j k l hij hkl
    rw [← fullARGBiallelicMass_joint_pair_moment R hR x y a b hij hkl, h,
      qProbBiallelicMass_joint_pair_moment ha' hb' hρ hij hkl]
  · intro h
    apply fullARGBiallelicMass_three_eq_qProb_of_joint_pair_moments R hR x y a b ha hb hρ
    intro S T hS hT
    obtain ⟨i,j,hij,rfl⟩ := Finset.card_eq_two.mp hS
    obtain ⟨k,l,hkl,rfl⟩ := Finset.card_eq_two.mp hT
    rw [fullARGBiallelicMass_joint_pair_moment R hR x y a b hij hkl,
      qProbBiallelicMass_joint_pair_moment ha' hb' hρ hij hkl]
    exact h i j k l hij hkl

end Rhone.Coalescent.BiallelicObservation
