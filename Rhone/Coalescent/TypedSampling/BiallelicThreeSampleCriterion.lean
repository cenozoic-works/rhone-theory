/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.TypedSampling.BiallelicSamplingSymmetry
public import Rhone.Coalescent.TypedSampling.BiallelicObservationSymmetry
public import Rhone.Coalescent.TwoLocus.SamplingNormalization

/-! # The remaining even moments for actual biallelic ARG and recursion laws -/

@[expose] public section
namespace Rhone.Coalescent.BiallelicObservation

open Finset MeasureTheory ProbabilityTheory IntervalProcess SmcPrime TypedAncestralChain
  TwoLocusGenealogy
open scoped NNReal

def flipAlleleEquiv : Fin 2 ≃ Fin 2 :=
  ⟨flipAllele, flipAllele, flipAllele_involutive, flipAllele_involutive⟩

noncomputable def fullARGBiallelicMass {N : ℕ} (R : ℝ) (x y : GenomicProbe) (a b : ℝ≥0)
    (w : (Fin N → Fin 2) × (Fin N → Fin 2)) : ℝ :=
  ((fullARGGenealogyLaw N R).bind
    (twoProbePIMObservationKernel x y (PMF.uniformOfFintype (Fin 2))
      (PMF.uniformOfFintype (Fin 2)) a b)).real {w}

noncomputable def qProbBiallelicMass {N : ℕ} (a b ρ : ℝ)
    (w : (Fin N → Fin 2) × (Fin N → Fin 2)) : ℝ :=
  qProb a b ρ (fun _ => 1 / 2) (fun _ => 1 / 2) (cSample w.1 w.2)

theorem fullARGBiallelicMass_flip {N : ℕ} (R : ℝ) (x y : GenomicProbe) (a b : ℝ≥0) :
    (∀ w, fullARGBiallelicMass (N := N) R x y a b (flipPatternLeft w) =
      fullARGBiallelicMass R x y a b w) ∧
    (∀ w, fullARGBiallelicMass (N := N) R x y a b (flipPatternRight w) =
      fullARGBiallelicMass R x y a b w) := by
  let π := PMF.uniformOfFintype (Fin 2)
  constructor
  · intro w
    exact congrArg ENNReal.toReal (bind_twoProbePIM_rename_singleton
      (fullARGGenealogyLaw N R) x y π π a b flipAlleleEquiv (Equiv.refl _)
      (fun _ => by simp only [π, PMF.uniformOfFintype_apply]) (fun _ => rfl) w)
  · intro w
    exact congrArg ENNReal.toReal (bind_twoProbePIM_rename_singleton
      (fullARGGenealogyLaw N R) x y π π a b (Equiv.refl _) flipAlleleEquiv
      (fun _ => rfl) (fun _ => by simp only [π, PMF.uniformOfFintype_apply]) w)

theorem qProbBiallelicMass_flip {N : ℕ} {a b ρ : ℝ} (ha : 0 < a) (hb : 0 < b) (hρ : 0 ≤ ρ) :
    (∀ w, qProbBiallelicMass (N := N) a b ρ (flipPatternLeft w) = qProbBiallelicMass a b ρ w) ∧
    (∀ w, qProbBiallelicMass (N := N) a b ρ (flipPatternRight w) = qProbBiallelicMass a b ρ w) := by
  constructor
  · intro w
    exact qProb_cSample_rename_uniform ha hb hρ flipAlleleEquiv (Equiv.refl _) w.1 w.2
  · intro w
    exact qProb_cSample_rename_uniform ha hb hρ (Equiv.refl _) flipAlleleEquiv w.1 w.2

theorem fullARGBiallelicMass_odd_moment {N : ℕ} (R : ℝ) (x y : GenomicProbe)
    (a b : ℝ≥0) (S T : Finset (Fin N)) (h : Odd S.card ∨ Odd T.card) :
    twoSiteMoment (fullARGBiallelicMass R x y a b) S T = 0 := by
  rcases h with h | h
  · exact twoSiteMoment_eq_zero_of_odd_left _ (fullARGBiallelicMass_flip R x y a b).1 S T h
  · exact twoSiteMoment_eq_zero_of_odd_right _ (fullARGBiallelicMass_flip R x y a b).2 S T h

theorem qProbBiallelicMass_odd_moment {N : ℕ} {a b ρ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hρ : 0 ≤ ρ) (S T : Finset (Fin N))
    (h : Odd S.card ∨ Odd T.card) :
    twoSiteMoment (qProbBiallelicMass a b ρ) S T = 0 := by
  rcases h with h | h
  · exact twoSiteMoment_eq_zero_of_odd_left _ (qProbBiallelicMass_flip ha hb hρ).1 S T h
  · exact twoSiteMoment_eq_zero_of_odd_right _ (qProbBiallelicMass_flip ha hb hρ).2 S T h

theorem fullARGBiallelicMass_three_eq_qProb_of_even_moments (R : ℝ) (x y : GenomicProbe)
    (a b : ℝ≥0) {ρ : ℝ} (ha : 0 < a) (hb : 0 < b) (hρ : 0 ≤ ρ)
    (h : ∀ S T : Finset (Fin 3), (S = ∅ ∨ S.card = 2) → (T = ∅ ∨ T.card = 2) →
      twoSiteMoment (fullARGBiallelicMass R x y a b) S T =
        twoSiteMoment (qProbBiallelicMass (a : ℝ) (b : ℝ) ρ) S T) :
    fullARGBiallelicMass (N := 3) R x y a b = qProbBiallelicMass (a : ℝ) (b : ℝ) ρ := by
  have hp := fullARGBiallelicMass_flip (N := 3) R x y a b
  have hq := qProbBiallelicMass_flip (N := 3) (by exact_mod_cast ha) (by exact_mod_cast hb) hρ
  exact threeSample_law_eq_of_even_moments _ _ hp.1 hp.2 hq.1 hq.2 h

theorem fullARGBiallelicMass_empty_moment (N : ℕ) (R : ℝ) (x y : GenomicProbe) (a b : ℝ≥0) :
    twoSiteMoment (fullARGBiallelicMass (N := N) R x y a b) ∅ ∅ = 1 := by
  let π := PMF.uniformOfFintype (Fin 2)
  let K := twoProbePIMObservationKernel (N := N) x y π π a b
  let := twoProbePIMObservationKernel_isMarkov (N := N) x y π π a b
  let ν : Kernel Unit (Genealogy N) := Kernel.const Unit (fullARGGenealogyLaw N R)
  let μ := (K ∘ₖ ν) ()
  have : IsProbabilityMeasure μ := inferInstance
  simp only [twoSiteMoment, subsetSign, prod_empty, mul_one]
  change (∑ w, μ.real {w}) = 1
  rw [sum_measureReal_singleton, coe_univ]
  simp [measureReal_def]

theorem qProbBiallelicMass_empty_moment (N : ℕ) {a b ρ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hρ : 0 ≤ ρ) :
    twoSiteMoment (qProbBiallelicMass (N := N) a b ρ) ∅ ∅ = 1 := by
  let π : Fin 2 → ℝ := fun _ => 1 / 2
  have hadm : Adm a b ρ π π :=
    ⟨ha.le,hb.le,hρ,fun _ => by norm_num [π],fun _ => by norm_num [π],
      by norm_num [π],by norm_num [π]⟩
  simp only [twoSiteMoment, subsetSign, prod_empty, mul_one]
  exact sum_qProb_cSample_eq_one (n := N) hadm ha hb

theorem fullARGBiallelicMass_three_eq_qProb_of_pair_moments (R : ℝ) (x y : GenomicProbe)
    (a b : ℝ≥0) {ρ : ℝ} (ha : 0 < a) (hb : 0 < b) (hρ : 0 ≤ ρ)
    (h : ∀ S T : Finset (Fin 3), (S = ∅ ∨ S.card = 2) → (T = ∅ ∨ T.card = 2) →
      (S ≠ ∅ ∨ T ≠ ∅) →
      twoSiteMoment (fullARGBiallelicMass R x y a b) S T =
        twoSiteMoment (qProbBiallelicMass (a : ℝ) (b : ℝ) ρ) S T) :
    fullARGBiallelicMass (N := 3) R x y a b = qProbBiallelicMass (a : ℝ) (b : ℝ) ρ := by
  apply fullARGBiallelicMass_three_eq_qProb_of_even_moments R x y a b ha hb hρ
  intro S T hS hT
  by_cases hne : S ≠ ∅ ∨ T ≠ ∅
  · exact h S T hS hT hne
  · have hs : S = ∅ := by aesop
    have ht : T = ∅ := by aesop
    subst S T
    rw [fullARGBiallelicMass_empty_moment,
      qProbBiallelicMass_empty_moment 3 (by exact_mod_cast ha) (by exact_mod_cast hb) hρ]

end Rhone.Coalescent.BiallelicObservation
