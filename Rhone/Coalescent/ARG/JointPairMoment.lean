/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.ARG.BiallelicPairMoments
public import Rhone.Coalescent.TypedSampling.SelectedBiallelicPairSampling

/-! # Marked two-site pair moments as selected genealogy transforms -/

@[expose] public section

namespace Rhone.Coalescent.BiallelicObservation

open Finset MeasureTheory ProbabilityTheory SmcPrime IntervalProcess
open scoped ENNReal NNReal

theorem fullARGBiallelicMass_joint_pair_moment {N : ℕ} (R : ℝ) (hR : 0 ≤ R)
    (x y : GenomicProbe) (a b : ℝ≥0) {i j k l : Fin N} (hij : i ≠ j) (hkl : k ≠ l) :
    twoSiteMoment (fullARGBiallelicMass R x y a b) {i,j} {k,l} =
      ∫ g : Genealogy N, Real.exp (-((a : ℝ) * (g x i j).toReal +
        (b : ℝ) * (g y k l).toReal)) ∂fullARGGenealogyLaw N R := by
  let π := PMF.uniformOfFintype (Fin 2)
  let A := probePIMObservationKernel (N := N) x π a
  let B := probePIMObservationKernel (N := N) y π b
  let K := twoProbePIMObservationKernel (N := N) x y π π a b
  let := twoProbePIMObservationKernel_isMarkov (N := N) x y π π a b
  let := probePIMObservationKernel_isMarkov (N := N) x π a
  let := probePIMObservationKernel_isMarkov (N := N) y π b
  let μ := fullARGGenealogyLaw N R
  let ν : Kernel Unit (Genealogy N) := Kernel.const Unit μ
  let m := (K ∘ₖ ν) ()
  have : IsProbabilityMeasure m := inferInstance
  let f (w : Fin N → Fin 2) : ℝ := alleleSign (w i) * alleleSign (w j)
  let g (w : Fin N → Fin 2) : ℝ := alleleSign (w k) * alleleSign (w l)
  have he : twoSiteMoment (fullARGBiallelicMass R x y a b) {i,j} {k,l} =
      ∫ w, f w.1 * g w.2 ∂m := by
    rw [integral_fintype Integrable.of_finite]
    unfold twoSiteMoment
    change (∑ w, m.real {w} * _) = _
    apply Finset.sum_congr rfl
    intro w _
    simp [subsetSign, Finset.prod_insert, hij, hkl, smul_eq_mul, f, g]
  have hi : Integrable (fun w => f w.1 * g w.2) ((K ∘ₖ ν) ()) := Integrable.of_finite
  rw [he, Kernel.integral_comp hi]
  change (∫ d, (∫ w, f w.1 * g w.2 ∂(A.prod B) d) ∂μ) = _
  apply integral_congr_ae
  filter_upwards [fullARGGenealogyLaw_ae_finite N R hR,
    fullARGGenealogyLaw_ae_ultrametric N R hR] with d hf hu
  rw [Kernel.prod_apply, integral_prod_mul f g]
  change (∫ w, alleleSign (w i) * alleleSign (w j) ∂pairTablePIMMutationKernel π a (d x)) *
    (∫ w, alleleSign (w k) * alleleSign (w l) ∂pairTablePIMMutationKernel π b (d y)) = _
  rw [pairTable_integral_sign_pair (d x) a (fun i j => (hf x i j).ne)
      (hu x).2.1 (hu x).2.2 (hu x).1 i j,
    pairTable_integral_sign_pair (d y) b (fun i j => (hf y i j).ne)
      (hu y).2.1 (hu y).2.2 (hu y).1 k l,
    ← Real.exp_add]
  congr 1
  ring

theorem fullARGBiallelicMass_three_eq_qProb_of_joint_pair_moments (R : ℝ) (hR : 0 ≤ R)
    (x y : GenomicProbe) (a b : ℝ≥0) {ρ : ℝ} (ha : 0 < a) (hb : 0 < b) (hρ : 0 ≤ ρ)
    (h : ∀ S T : Finset (Fin 3), S.card = 2 → T.card = 2 →
      twoSiteMoment (fullARGBiallelicMass R x y a b) S T =
        twoSiteMoment (qProbBiallelicMass (a : ℝ) (b : ℝ) ρ) S T) :
    fullARGBiallelicMass (N := 3) R x y a b = qProbBiallelicMass (a : ℝ) (b : ℝ) ρ := by
  apply fullARGBiallelicMass_three_eq_qProb_of_pair_moments R x y a b ha hb hρ
  intro S T hS hT hne
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  rcases hS with rfl | hS <;> rcases hT with rfl | hT
  · exact False.elim (hne.elim (fun hn => hn rfl) (fun hn => hn rfl))
  · obtain ⟨i,j,hij,rfl⟩ := Finset.card_eq_two.mp hT
    rw [fullARGBiallelicMass_right_pair_moment R hR x y a b hij,
      qProbBiallelicMass_right_pair_moment ha' hb' hρ hij]
  · obtain ⟨i,j,hij,rfl⟩ := Finset.card_eq_two.mp hS
    rw [fullARGBiallelicMass_left_pair_moment R hR x y a b hij,
      qProbBiallelicMass_left_pair_moment ha' hb' hρ hij]
  · exact h S T hS hT

end Rhone.Coalescent.BiallelicObservation
