/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Mathlib.Analysis.Calculus.Monotone
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Rhone.Statistics.EValues.BallEnclosure
public import Rhone.Statistics.EValues.CompositeNullBetting

/-! # KING-robust kinship, VanRaden GRM, runs of homozygosity, and kinship betting e-processes -/

@[expose] public section

open Filter Finset MeasureTheory ProbabilityTheory
open Rhone.Statistics.DependenceBudget Rhone.Statistics.DependentPairedTest
open Rhone.Statistics.EValues
open scoped BigOperators ENNReal MeasureTheory Topology

namespace Rhone.Statistics.Gwas.Kinship

section KingRobustKinship

abbrev DipPair := Fin 3 × Fin 3

noncomputable def cottermanKinship (k1 k2 : ℝ) : ℝ := k2 / 2 + k1 / 4

def hweGenotypeProb (p : ℝ) (g : Fin 3) : ℝ :=
  match g.1 with
  | 0 => (1 - p) ^ 2
  | 1 => 2 * p * (1 - p)
  | _ => p ^ 2

def ibd0Prob (p : ℝ) (g : DipPair) : ℝ :=
  hweGenotypeProb p g.1 * hweGenotypeProb p g.2

def ibd1Prob (p : ℝ) (g : DipPair) : ℝ :=
  match g.1.1, g.2.1 with
  | 0, 0 => (1 - p) ^ 3
  | 0, 1 => p * (1 - p) ^ 2
  | 1, 0 => p * (1 - p) ^ 2
  | 1, 1 => p * (1 - p)
  | 1, 2 => p ^ 2 * (1 - p)
  | 2, 1 => p ^ 2 * (1 - p)
  | 2, 2 => p ^ 3
  | _, _ => 0

def ibd2Prob (p : ℝ) (g : DipPair) : ℝ :=
  match g.1.1, g.2.1 with
  | 0, 0 => (1 - p) ^ 2
  | 1, 1 => 2 * p * (1 - p)
  | 2, 2 => p ^ 2
  | _, _ => 0

def cottermanMass (k0 k1 k2 p : ℝ) (g : DipPair) : ℝ :=
  k0 * ibd0Prob p g + k1 * ibd1Prob p g + k2 * ibd2Prob p g

lemma hweGenotypeProb_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (g : Fin 3) :
    0 ≤ hweGenotypeProb p g := by
  have h1p : 0 ≤ 1 - p := sub_nonneg.mpr hp1
  fin_cases g <;> simp only [hweGenotypeProb] <;> positivity

lemma ibd0Prob_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (g : DipPair) :
    0 ≤ ibd0Prob p g :=
  mul_nonneg (hweGenotypeProb_nonneg hp0 hp1 g.1) (hweGenotypeProb_nonneg hp0 hp1 g.2)

lemma ibd1Prob_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (g : DipPair) :
    0 ≤ ibd1Prob p g := by
  have h1p : 0 ≤ 1 - p := sub_nonneg.mpr hp1
  rcases g with ⟨g1, g2⟩
  fin_cases g1 <;> fin_cases g2 <;> simp only [ibd1Prob] <;> positivity

lemma ibd2Prob_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (g : DipPair) :
    0 ≤ ibd2Prob p g := by
  have h1p : 0 ≤ 1 - p := sub_nonneg.mpr hp1
  rcases g with ⟨g1, g2⟩
  fin_cases g1 <;> fin_cases g2 <;> simp only [ibd2Prob] <;> positivity

lemma cottermanMass_nonneg {k0 k1 k2 p : ℝ}
    (hk0 : 0 ≤ k0) (hk1 : 0 ≤ k1) (hk2 : 0 ≤ k2)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (g : DipPair) :
    0 ≤ cottermanMass k0 k1 k2 p g := by
  unfold cottermanMass
  have h0 := ibd0Prob_nonneg hp0 hp1 g
  have h1 := ibd1Prob_nonneg hp0 hp1 g
  have h2 := ibd2Prob_nonneg hp0 hp1 g
  positivity

lemma sum_cottermanMass {k0 k1 k2 p : ℝ} (hsum : k0 + k1 + k2 = 1) :
    ∑ g : DipPair, cottermanMass k0 k1 k2 p g = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [Fin.sum_univ_three, cottermanMass, ibd0Prob, ibd1Prob, ibd2Prob, hweGenotypeProb,
    Fin.val_zero, Fin.val_one, Fin.val_two]
  linear_combination hsum

noncomputable def cottermanLaw (k0 k1 k2 p : ℝ)
    (hk0 : 0 ≤ k0) (hk1 : 0 ≤ k1) (hk2 : 0 ≤ k2) (hsum : k0 + k1 + k2 = 1)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : Law DipPair where
  mass := cottermanMass k0 k1 k2 p
  nonneg := cottermanMass_nonneg hk0 hk1 hk2 hp0 hp1
  total := sum_cottermanMass hsum

def indHetShared (g : DipPair) : ℝ :=
  if g.1 = 1 ∧ g.2 = 1 then 1 else 0

def indOppHom (g : DipPair) : ℝ :=
  if (g.1 = 0 ∧ g.2 = 2) ∨ (g.1 = 2 ∧ g.2 = 0) then 1 else 0

def indHet1 (g : DipPair) : ℝ :=
  if g.1 = 1 then 1 else 0

def indHet2 (g : DipPair) : ℝ :=
  if g.2 = 1 then 1 else 0

def kingNumObs (g : DipPair) : ℝ :=
  indHetShared g - 2 * indOppHom g

def kingDenObs (g : DipPair) : ℝ :=
  indHet1 g + indHet2 g

theorem prob_hetShared_cotterman {k0 k1 k2 p : ℝ}
    (hk0 : 0 ≤ k0) (hk1 : 0 ≤ k1) (hk2 : 0 ≤ k2) (hsum : k0 + k1 + k2 = 1)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    rejection (cottermanLaw k0 k1 k2 p hk0 hk1 hk2 hsum hp0 hp1) indHetShared =
    4 * k0 * p ^ 2 * (1 - p) ^ 2 + k1 * p * (1 - p) + 2 * k2 * p * (1 - p) := by
  unfold rejection cottermanLaw
  rw [Fintype.sum_prod_type]
  simp only [Fin.sum_univ_three, cottermanMass, ibd0Prob, ibd1Prob, ibd2Prob, hweGenotypeProb,
    indHetShared, Fin.val_zero, Fin.val_one, Fin.val_two]
  norm_num
  ring

theorem prob_oppHom_cotterman {k0 k1 k2 p : ℝ}
    (hk0 : 0 ≤ k0) (hk1 : 0 ≤ k1) (hk2 : 0 ≤ k2) (hsum : k0 + k1 + k2 = 1)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    rejection (cottermanLaw k0 k1 k2 p hk0 hk1 hk2 hsum hp0 hp1) indOppHom =
    2 * k0 * p ^ 2 * (1 - p) ^ 2 := by
  unfold rejection cottermanLaw
  rw [Fintype.sum_prod_type]
  simp only [Fin.sum_univ_three, cottermanMass, ibd0Prob, ibd1Prob, ibd2Prob, hweGenotypeProb,
    indOppHom, Fin.val_zero, Fin.val_one, Fin.val_two]
  norm_num
  ring

theorem prob_het1_cotterman {k0 k1 k2 p : ℝ}
    (hk0 : 0 ≤ k0) (hk1 : 0 ≤ k1) (hk2 : 0 ≤ k2) (hsum : k0 + k1 + k2 = 1)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    rejection (cottermanLaw k0 k1 k2 p hk0 hk1 hk2 hsum hp0 hp1) indHet1 =
    2 * p * (1 - p) := by
  unfold rejection cottermanLaw
  rw [Fintype.sum_prod_type]
  simp only [Fin.sum_univ_three, cottermanMass, ibd0Prob, ibd1Prob, ibd2Prob, hweGenotypeProb,
    indHet1, Fin.val_zero, Fin.val_one, Fin.val_two]
  norm_num
  linear_combination 2 * p * (1 - p) * hsum

theorem prob_het2_cotterman {k0 k1 k2 p : ℝ}
    (hk0 : 0 ≤ k0) (hk1 : 0 ≤ k1) (hk2 : 0 ≤ k2) (hsum : k0 + k1 + k2 = 1)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    rejection (cottermanLaw k0 k1 k2 p hk0 hk1 hk2 hsum hp0 hp1) indHet2 =
    2 * p * (1 - p) := by
  unfold rejection cottermanLaw
  rw [Fintype.sum_prod_type]
  simp only [Fin.sum_univ_three, cottermanMass, ibd0Prob, ibd1Prob, ibd2Prob, hweGenotypeProb,
    indHet2, Fin.val_zero, Fin.val_one, Fin.val_two]
  norm_num
  linear_combination 2 * p * (1 - p) * hsum

theorem king_num_locus_expect {k0 k1 k2 p : ℝ}
    (hk0 : 0 ≤ k0) (hk1 : 0 ≤ k1) (hk2 : 0 ≤ k2) (hsum : k0 + k1 + k2 = 1)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    rejection (cottermanLaw k0 k1 k2 p hk0 hk1 hk2 hsum hp0 hp1) kingNumObs =
    4 * cottermanKinship k1 k2 * p * (1 - p) := by
  have hlin : rejection (cottermanLaw k0 k1 k2 p hk0 hk1 hk2 hsum hp0 hp1) kingNumObs =
      rejection (cottermanLaw k0 k1 k2 p hk0 hk1 hk2 hsum hp0 hp1) indHetShared -
      2 * rejection (cottermanLaw k0 k1 k2 p hk0 hk1 hk2 hsum hp0 hp1) indOppHom := by
    unfold rejection kingNumObs
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun g _ => ?_
    ring
  rw [hlin, prob_hetShared_cotterman, prob_oppHom_cotterman, cottermanKinship]
  ring

theorem king_den_locus_expect {k0 k1 k2 p : ℝ}
    (hk0 : 0 ≤ k0) (hk1 : 0 ≤ k1) (hk2 : 0 ≤ k2) (hsum : k0 + k1 + k2 = 1)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    rejection (cottermanLaw k0 k1 k2 p hk0 hk1 hk2 hsum hp0 hp1) kingDenObs =
    4 * p * (1 - p) := by
  have hlin : rejection (cottermanLaw k0 k1 k2 p hk0 hk1 hk2 hsum hp0 hp1) kingDenObs =
      rejection (cottermanLaw k0 k1 k2 p hk0 hk1 hk2 hsum hp0 hp1) indHet1 +
      rejection (cottermanLaw k0 k1 k2 p hk0 hk1 hk2 hsum hp0 hp1) indHet2 := by
    unfold rejection kingDenObs
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun g _ => ?_
    ring
  rw [hlin, prob_het1_cotterman, prob_het2_cotterman]
  ring

theorem king_num_expect_eq {M : ℕ} {k0 k1 k2 : ℝ} (p : Fin M → ℝ)
    (hk0 : 0 ≤ k0) (hk1 : 0 ≤ k1) (hk2 : 0 ≤ k2) (hsum : k0 + k1 + k2 = 1)
    (hp : ∀ ℓ : Fin M, 0 < p ℓ ∧ p ℓ < 1) :
    ∑ ℓ : Fin M,
      rejection (cottermanLaw k0 k1 k2 (p ℓ) hk0 hk1 hk2 hsum (hp ℓ).1.le (hp ℓ).2.le) kingNumObs =
    4 * cottermanKinship k1 k2 * ∑ ℓ : Fin M, p ℓ * (1 - p ℓ) := by
  simp_rw [king_num_locus_expect, mul_assoc, ← Finset.mul_sum]

theorem king_den_expect_eq {M : ℕ} {k0 k1 k2 : ℝ} (p : Fin M → ℝ)
    (hk0 : 0 ≤ k0) (hk1 : 0 ≤ k1) (hk2 : 0 ≤ k2) (hsum : k0 + k1 + k2 = 1)
    (hp : ∀ ℓ : Fin M, 0 < p ℓ ∧ p ℓ < 1) :
    ∑ ℓ : Fin M,
      rejection (cottermanLaw k0 k1 k2 (p ℓ) hk0 hk1 hk2 hsum (hp ℓ).1.le (hp ℓ).2.le) kingDenObs =
    4 * ∑ ℓ : Fin M, p ℓ * (1 - p ℓ) := by
  simp_rw [king_den_locus_expect, mul_assoc, ← Finset.mul_sum]

lemma sum_het_pos {M : ℕ} (hM : 0 < M) (p : Fin M → ℝ)
    (hp : ∀ ℓ : Fin M, 0 < p ℓ ∧ p ℓ < 1) :
    0 < ∑ ℓ : Fin M, p ℓ * (1 - p ℓ) := by
  refine Finset.sum_pos (fun ℓ _ => ?_) ?_
  · have h1 : 0 < p ℓ := (hp ℓ).1
    have h2 : 0 < 1 - p ℓ := sub_pos.mpr (hp ℓ).2
    positivity
  · exact ⟨⟨0, hM⟩, Finset.mem_univ _⟩

theorem king_robust_ratio_exact {M : ℕ} (hM : 0 < M) {k0 k1 k2 : ℝ} (p : Fin M → ℝ)
    (hk0 : 0 ≤ k0) (hk1 : 0 ≤ k1) (hk2 : 0 ≤ k2) (hsum : k0 + k1 + k2 = 1)
    (hp : ∀ ℓ : Fin M, 0 < p ℓ ∧ p ℓ < 1) :
    (∑ ℓ : Fin M,
      rejection (cottermanLaw k0 k1 k2 (p ℓ) hk0 hk1 hk2 hsum (hp ℓ).1.le (hp ℓ).2.le) kingNumObs) /
    (∑ ℓ : Fin M,
      rejection (cottermanLaw k0 k1 k2 (p ℓ) hk0 hk1 hk2 hsum (hp ℓ).1.le (hp ℓ).2.le) kingDenObs) =
    cottermanKinship k1 k2 := by
  rw [king_num_expect_eq p hk0 hk1 hk2 hsum hp, king_den_expect_eq p hk0 hk1 hk2 hsum hp]
  have hS : (∑ ℓ : Fin M, p ℓ * (1 - p ℓ)) ≠ 0 := (sum_het_pos hM p hp).ne'
  field_simp [hS]

theorem king_kinship_canonical_relationships :
    cottermanKinship 0 1 = 1 / 2 ∧
    cottermanKinship 1 0 = 1 / 4 ∧
    cottermanKinship (1 / 2) (1 / 4) = 1 / 4 ∧
    cottermanKinship (1 / 2) 0 = 1 / 8 ∧
    cottermanKinship (1 / 4) 0 = 1 / 16 ∧
    cottermanKinship 0 0 = 0 := by
  unfold cottermanKinship
  norm_num

noncomputable def crossPopUnrelatedLaw (p1 p2 : ℝ)
    (hp10 : 0 ≤ p1) (hp11 : p1 ≤ 1) (hp20 : 0 ≤ p2) (hp21 : p2 ≤ 1) : Law DipPair where
  mass g := hweGenotypeProb p1 g.1 * hweGenotypeProb p2 g.2
  nonneg g := mul_nonneg (hweGenotypeProb_nonneg hp10 hp11 g.1)
    (hweGenotypeProb_nonneg hp20 hp21 g.2)
  total := by
    rw [Fintype.sum_prod_type]
    simp only [Fin.sum_univ_three, hweGenotypeProb, Fin.val_zero, Fin.val_one, Fin.val_two]
    ring

theorem king_crossPop_locus_expect {p1 p2 : ℝ}
    (hp10 : 0 ≤ p1) (hp11 : p1 ≤ 1) (hp20 : 0 ≤ p2) (hp21 : p2 ≤ 1) :
    rejection (crossPopUnrelatedLaw p1 p2 hp10 hp11 hp20 hp21) kingNumObs =
    -2 * (p1 - p2) ^ 2 := by
  unfold rejection crossPopUnrelatedLaw kingNumObs indHetShared indOppHom
  rw [Fintype.sum_prod_type]
  simp only [Fin.sum_univ_three, hweGenotypeProb, Fin.val_zero, Fin.val_one, Fin.val_two]
  norm_num
  ring

theorem king_crossPop_multi_expect {M : ℕ} (p1 p2 : Fin M → ℝ)
    (hp1 : ∀ ℓ : Fin M, 0 ≤ p1 ℓ ∧ p1 ℓ ≤ 1)
    (hp2 : ∀ ℓ : Fin M, 0 ≤ p2 ℓ ∧ p2 ℓ ≤ 1) :
    ∑ ℓ : Fin M,
      rejection (crossPopUnrelatedLaw (p1 ℓ) (p2 ℓ) (hp1 ℓ).1 (hp1 ℓ).2 (hp2 ℓ).1 (hp2 ℓ).2)
        kingNumObs =
    -2 * ∑ ℓ : Fin M, (p1 ℓ - p2 ℓ) ^ 2 := by
  simp_rw [king_crossPop_locus_expect, ← Finset.mul_sum]

theorem king_crossPop_neg {M : ℕ} (p1 p2 : Fin M → ℝ)
    (hp1 : ∀ ℓ : Fin M, 0 ≤ p1 ℓ ∧ p1 ℓ ≤ 1)
    (hp2 : ∀ ℓ : Fin M, 0 ≤ p2 ℓ ∧ p2 ℓ ≤ 1)
    (hdiff : ∃ ℓ : Fin M, p1 ℓ ≠ p2 ℓ) :
    ∑ ℓ : Fin M,
      rejection (crossPopUnrelatedLaw (p1 ℓ) (p2 ℓ) (hp1 ℓ).1 (hp1 ℓ).2 (hp2 ℓ).1 (hp2 ℓ).2)
        kingNumObs < 0 := by
  rw [king_crossPop_multi_expect p1 p2 hp1 hp2]
  obtain ⟨ℓ0, hℓ0⟩ := hdiff
  have hpos : 0 < ∑ ℓ : Fin M, (p1 ℓ - p2 ℓ) ^ 2 := by
    refine Finset.sum_pos' (fun ℓ _ => sq_nonneg _) ⟨ℓ0, Finset.mem_univ ℓ0, ?_⟩
    exact sq_pos_of_ne_zero (sub_ne_zero.mpr hℓ0)
  linarith

end KingRobustKinship

section VanRadenGRM

def centeredGenotype {n M : ℕ} (g : Fin n → Fin M → ℝ) (p : Fin M → ℝ)
    (i : Fin n) (ℓ : Fin M) : ℝ :=
  g i ℓ - 2 * p ℓ

def vanRadenDenom {M : ℕ} (p : Fin M → ℝ) : ℝ :=
  2 * ∑ ℓ : Fin M, p ℓ * (1 - p ℓ)

noncomputable def vanRadenGRM {n M : ℕ} (Z : Fin n → Fin M → ℝ) (p : Fin M → ℝ) (i j : Fin n) :
    ℝ :=
  (∑ ℓ : Fin M, Z i ℓ * Z j ℓ) / vanRadenDenom p

theorem vanRadenGRM_symm {n M : ℕ} (Z : Fin n → Fin M → ℝ) (p : Fin M → ℝ) (i j : Fin n) :
    vanRadenGRM Z p i j = vanRadenGRM Z p j i := by
  unfold vanRadenGRM
  congr 1
  refine Finset.sum_congr rfl fun ℓ _ => mul_comm _ _

theorem vanRadenGRM_quadForm_eq {n M : ℕ} (Z : Fin n → Fin M → ℝ) (p : Fin M → ℝ)
    (v : Fin n → ℝ) :
    ∑ i : Fin n, ∑ j : Fin n, v i * vanRadenGRM Z p i j * v j =
    (∑ ℓ : Fin M, (∑ i : Fin n, v i * Z i ℓ) ^ 2) / vanRadenDenom p := by
  unfold vanRadenGRM
  have hrew : ∀ i j : Fin n,
      v i * ((∑ ℓ : Fin M, Z i ℓ * Z j ℓ) / vanRadenDenom p) * v j =
      (∑ ℓ : Fin M, (v i * Z i ℓ) * (v j * Z j ℓ)) / vanRadenDenom p := by
    intro i j
    rw [mul_div_assoc', div_mul_eq_mul_div, Finset.mul_sum, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    ring
  simp_rw [hrew, ← Finset.sum_div]
  congr 1
  calc
    ∑ i : Fin n, ∑ j : Fin n, ∑ ℓ : Fin M, (v i * Z i ℓ) * (v j * Z j ℓ)
      = ∑ i : Fin n, ∑ ℓ : Fin M, ∑ j : Fin n, (v i * Z i ℓ) * (v j * Z j ℓ) := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ ℓ : Fin M, ∑ i : Fin n, ∑ j : Fin n, (v i * Z i ℓ) * (v j * Z j ℓ) :=
          Finset.sum_comm
    _ = ∑ ℓ : Fin M, (∑ i : Fin n, v i * Z i ℓ) ^ 2 := by
          refine Finset.sum_congr rfl fun ℓ _ => ?_
          rw [sq, Finset.sum_mul_sum]

theorem vanRadenGRM_psd {n M : ℕ} (Z : Fin n → Fin M → ℝ) (p : Fin M → ℝ)
    (hp : ∀ ℓ : Fin M, 0 ≤ p ℓ ∧ p ℓ ≤ 1) (v : Fin n → ℝ) :
    0 ≤ ∑ i : Fin n, ∑ j : Fin n, v i * vanRadenGRM Z p i j * v j := by
  rw [vanRadenGRM_quadForm_eq]
  refine div_nonneg (Finset.sum_nonneg fun ℓ _ => sq_nonneg _) ?_
  unfold vanRadenDenom
  refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun ℓ _ => ?_)
  exact mul_nonneg (hp ℓ).1 (sub_nonneg.mpr (hp ℓ).2)

theorem vanRadenGRM_offdiag_expect_locus {k0 k1 k2 p : ℝ}
    (hk0 : 0 ≤ k0) (hk1 : 0 ≤ k1) (hk2 : 0 ≤ k2) (hsum : k0 + k1 + k2 = 1)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    rejection (cottermanLaw k0 k1 k2 p hk0 hk1 hk2 hsum hp0 hp1)
      (fun g => ((g.1 : ℝ) - 2 * p) * ((g.2 : ℝ) - 2 * p)) =
    4 * cottermanKinship k1 k2 * p * (1 - p) := by
  unfold rejection cottermanLaw cottermanKinship
  rw [Fintype.sum_prod_type]
  simp only [Fin.sum_univ_three, cottermanMass, ibd0Prob, ibd1Prob, ibd2Prob, hweGenotypeProb,
    Fin.val_zero, Fin.val_one, Fin.val_two]
  norm_num
  ring

theorem vanRadenGRM_offdiag_expect {M : ℕ} (hM : 0 < M) {k0 k1 k2 : ℝ} (p : Fin M → ℝ)
    (hk0 : 0 ≤ k0) (hk1 : 0 ≤ k1) (hk2 : 0 ≤ k2) (hsum : k0 + k1 + k2 = 1)
    (hp : ∀ ℓ : Fin M, 0 < p ℓ ∧ p ℓ < 1) :
    (∑ ℓ : Fin M,
      rejection (cottermanLaw k0 k1 k2 (p ℓ) hk0 hk1 hk2 hsum (hp ℓ).1.le (hp ℓ).2.le)
        (fun g => ((g.1 : ℝ) - 2 * p ℓ) * ((g.2 : ℝ) - 2 * p ℓ))) / vanRadenDenom p =
    2 * cottermanKinship k1 k2 := by
  simp_rw [vanRadenGRM_offdiag_expect_locus, mul_assoc, ← Finset.mul_sum]
  unfold vanRadenDenom
  have hS : (∑ ℓ : Fin M, p ℓ * (1 - p ℓ)) ≠ 0 := (sum_het_pos hM p hp).ne'
  field_simp [hS]
  ring

noncomputable def inbredGenotypeLaw (F p : ℝ)
    (hF0 : 0 ≤ F) (hF1 : F ≤ 1) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : Law (Fin 3) where
  mass g :=
    match g.1 with
    | 0 => (1 - p) ^ 2 + F * p * (1 - p)
    | 1 => 2 * p * (1 - p) * (1 - F)
    | _ => p ^ 2 + F * p * (1 - p)
  nonneg g := by
    have h1p : 0 ≤ 1 - p := sub_nonneg.mpr hp1
    have h1F : 0 ≤ 1 - F := sub_nonneg.mpr hF1
    fin_cases g <;> simp only <;> positivity
  total := by
    simp only [Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two]
    ring

theorem vanRadenGRM_diag_expect_locus {F p : ℝ}
    (hF0 : 0 ≤ F) (hF1 : F ≤ 1) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    rejection (inbredGenotypeLaw F p hF0 hF1 hp0 hp1) (fun g => ((g : ℝ) - 2 * p) ^ 2) =
    2 * (1 + F) * p * (1 - p) := by
  unfold rejection inbredGenotypeLaw
  simp only [Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two]
  norm_num
  ring

theorem vanRadenGRM_diag_expect {M : ℕ} (hM : 0 < M) {F : ℝ} (p : Fin M → ℝ)
    (hF0 : 0 ≤ F) (hF1 : F ≤ 1) (hp : ∀ ℓ : Fin M, 0 < p ℓ ∧ p ℓ < 1) :
    (∑ ℓ : Fin M,
      rejection (inbredGenotypeLaw F (p ℓ) hF0 hF1 (hp ℓ).1.le (hp ℓ).2.le)
        (fun g => ((g : ℝ) - 2 * p ℓ) ^ 2)) / vanRadenDenom p =
    1 + F := by
  simp_rw [vanRadenGRM_diag_expect_locus, mul_assoc, ← Finset.mul_sum]
  unfold vanRadenDenom
  have hS : (∑ ℓ : Fin M, p ℓ * (1 - p ℓ)) ≠ 0 := (sum_het_pos hM p hp).ne'
  field_simp [hS]

end VanRadenGRM

section RunsOfHomozygosity

noncomputable def fROH_ratio (g L_min : ℝ) : ℝ :=
  (1 + 2 * g * L_min) * Real.exp (-(2 * g * L_min))

noncomputable def fROH_expect (F_IBD g L_min : ℝ) : ℝ :=
  F_IBD * fROH_ratio g L_min

lemma hasDerivAt_fROH_antideriv (g x : ℝ) :
    HasDerivAt (fun t : ℝ => -(1 + 2 * g * t) * Real.exp (-(2 * g) * t))
      ((2 * g) ^ 2 * x * Real.exp (-(2 * g) * x)) x := by
  have h1 : HasDerivAt (fun t : ℝ => -(1 + 2 * g * t)) (-(2 * g)) x := by
    have ha : HasDerivAt (fun t : ℝ => 1 + 2 * g * t) (2 * g) x := by
      simpa using ((hasDerivAt_id x).const_mul (2 * g)).const_add 1
    exact ha.neg
  have h2 : HasDerivAt (fun t : ℝ => Real.exp (-(2 * g) * t))
      (-(2 * g) * Real.exp (-(2 * g) * x)) x := by
    have harg : HasDerivAt (fun t : ℝ => -(2 * g) * t) (-(2 * g)) x := by
      simpa using (hasDerivAt_id x).const_mul (-(2 * g))
    exact harg.exp.congr_deriv (by ring)
  exact (h1.mul h2).congr_deriv (by ring)

lemma tendsto_fROH_antideriv {g : ℝ} (hg : 0 < g) :
    Tendsto (fun t : ℝ => -(1 + 2 * g * t) * Real.exp (-(2 * g) * t)) atTop (𝓝 0) := by
  have hbase : Tendsto (fun u : ℝ => -(1 + u) * Real.exp (-u)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun u : ℝ => Real.exp (-u)) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero
    have h1 : Tendsto (fun u : ℝ => u * Real.exp (-u)) atTop (𝓝 0) := by
      simpa using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
    have hadd : Tendsto (fun u : ℝ => -(Real.exp (-u) + u * Real.exp (-u))) atTop (𝓝 0) := by
      simpa using (h0.add h1).neg
    refine hadd.congr fun u => ?_
    ring
  have hlin : Tendsto (fun t : ℝ => (2 * g) * t) atTop atTop :=
    Filter.Tendsto.const_mul_atTop (by linarith) tendsto_id
  refine (hbase.comp hlin).congr fun t => ?_
  simp only [Function.comp_apply]
  have harg : -(2 * g * t) = -(2 * g) * t := by ring
  rw [harg]

theorem fROH_integral_eq (F_IBD : ℝ) {g : ℝ} (hg : 0 < g) (L_min : ℝ) :
    F_IBD * (∫ x in Set.Ioi L_min, (2 * g) ^ 2 * x * Real.exp (-(2 * g) * x)) =
    fROH_expect F_IBD g L_min := by
  let H : ℝ → ℝ := fun t => -(1 + 2 * g * t) * Real.exp (-(2 * g) * t)
  let f : ℝ → ℝ := fun t => (2 * g) ^ 2 * t * Real.exp (-(2 * g) * t)
  have hderiv : ∀ t : ℝ, HasDerivAt H (f t) t := fun t => hasDerivAt_fROH_antideriv g t
  have hlim : Tendsto H atTop (𝓝 0) := tendsto_fROH_antideriv hg
  have hf_cont : Continuous f := by
    dsimp only [f]
    fun_prop
  have hint_tail : IntegrableOn f (Set.Ioi (max L_min 0)) := by
    refine integrableOn_Ioi_deriv_of_nonneg' (fun t _ => hderiv t) (fun t ht => ?_) hlim
    have ht0 : 0 ≤ t := le_trans (le_max_right L_min 0) (le_of_lt ht)
    dsimp only [f]
    positivity
  have hint_seg : IntegrableOn f (Set.Ioc L_min (max L_min 0)) :=
    hf_cont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hint : IntegrableOn f (Set.Ioi L_min) := by
    rw [← Set.Ioc_union_Ioi_eq_Ioi (le_max_left L_min 0)]
    exact hint_seg.union hint_tail
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' (fun t _ => hderiv t) hint hlim
  rw [hftc]
  unfold fROH_expect fROH_ratio
  dsimp only [H]
  have harg : -(2 * g) * L_min = -(2 * g * L_min) := by ring
  rw [harg]
  ring

theorem fROH_expect_zero (F_IBD g : ℝ) :
    fROH_expect F_IBD g 0 = F_IBD := by
  unfold fROH_expect fROH_ratio
  simp

theorem fROH_expect_bounds {F_IBD g L_min : ℝ}
    (hF : 0 ≤ F_IBD) (hg : 0 ≤ g) (hL : 0 ≤ L_min) :
    0 ≤ fROH_expect F_IBD g L_min ∧ fROH_expect F_IBD g L_min ≤ F_IBD := by
  unfold fROH_expect fROH_ratio
  have hu : 0 ≤ 2 * g * L_min := by positivity
  have hexp_pos : 0 < Real.exp (-(2 * g * L_min)) := Real.exp_pos _
  have hratio_le : (1 + 2 * g * L_min) * Real.exp (-(2 * g * L_min)) ≤ 1 := by
    have h1 : 1 + 2 * g * L_min ≤ Real.exp (2 * g * L_min) := by
      linarith [Real.add_one_le_exp (2 * g * L_min)]
    calc
      (1 + 2 * g * L_min) * Real.exp (-(2 * g * L_min))
        ≤ Real.exp (2 * g * L_min) * Real.exp (-(2 * g * L_min)) :=
          mul_le_mul_of_nonneg_right h1 hexp_pos.le
      _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  refine ⟨by positivity, ?_⟩
  calc
    F_IBD * ((1 + 2 * g * L_min) * Real.exp (-(2 * g * L_min)))
      ≤ F_IBD * 1 := mul_le_mul_of_nonneg_left hratio_le hF
    _ = F_IBD := mul_one F_IBD

theorem fROH_expect_strictAnti_in_Lmin {F_IBD g : ℝ} (hF : 0 < F_IBD) (hg : 0 < g) :
    StrictAntiOn (fROH_expect F_IBD g) (Set.Ici 0) := by
  have hd : ∀ L : ℝ, HasDerivAt (fROH_expect F_IBD g)
      (-(F_IBD * (2 * g) ^ 2 * L * Real.exp (-(2 * g * L)))) L := by
    intro L
    have h1 : HasDerivAt (fun x : ℝ => 1 + 2 * g * x) (2 * g) L := by
      simpa using ((hasDerivAt_id L).const_mul (2 * g)).const_add 1
    have h2 : HasDerivAt (fun x : ℝ => Real.exp (-(2 * g * x)))
        (-(2 * g) * Real.exp (-(2 * g * L))) L := by
      have harg : HasDerivAt (fun x : ℝ => -(2 * g * x)) (-(2 * g)) L := by
        simpa using ((hasDerivAt_id L).const_mul (2 * g)).fun_neg
      exact harg.exp.congr_deriv (by ring)
    have hmul := (h1.mul h2).const_mul F_IBD
    exact hmul.congr_deriv (by ring)
  refine strictAntiOn_of_deriv_neg (convex_Ici 0) ?_ ?_
  · exact (fun L _ => (hd L).continuousAt.continuousWithinAt)
  · intro L hL
    rw [interior_Ici] at hL
    have hLpos : 0 < L := hL
    rw [(hd L).deriv]
    have hpos : 0 < F_IBD * (2 * g) ^ 2 * L * Real.exp (-(2 * g * L)) := by positivity
    linarith

theorem fROH_ratio_strictAnti_in_age {L_min : ℝ} (hL : 0 < L_min) :
    StrictAntiOn (fun g => fROH_ratio g L_min) (Set.Ioi 0) := by
  have hd : ∀ g : ℝ, HasDerivAt (fun x : ℝ => fROH_ratio x L_min)
      (-((2 * L_min) ^ 2 * g * Real.exp (-(2 * g * L_min)))) g := by
    intro g
    have h1 : HasDerivAt (fun x : ℝ => 1 + 2 * x * L_min) (2 * L_min) g := by
      have hmul : HasDerivAt (fun x : ℝ => 2 * x * L_min) (2 * L_min) g := by
        simpa [mul_comm, mul_left_comm, mul_assoc] using
          (hasDerivAt_id g).const_mul (2 * L_min)
      simpa using hmul.const_add 1
    have h2 : HasDerivAt (fun x : ℝ => Real.exp (-(2 * x * L_min)))
        (-(2 * L_min) * Real.exp (-(2 * g * L_min))) g := by
      have harg : HasDerivAt (fun x : ℝ => -(2 * x * L_min)) (-(2 * L_min)) g := by
        have hmul : HasDerivAt (fun x : ℝ => 2 * x * L_min) (2 * L_min) g := by
          simpa [mul_comm, mul_left_comm, mul_assoc] using
            (hasDerivAt_id g).const_mul (2 * L_min)
        exact hmul.neg
      exact harg.exp.congr_deriv (by ring)
    exact (h1.mul h2).congr_deriv (by ring)
  refine strictAntiOn_of_deriv_neg (convex_Ioi 0) ?_ ?_
  · exact (fun g _ => (hd g).continuousAt.continuousWithinAt)
  · intro g hg
    rw [interior_Ioi] at hg
    have hgpos : 0 < g := hg
    rw [(hd g).deriv]
    have hpos : 0 < (2 * L_min) ^ 2 * g * Real.exp (-(2 * g * L_min)) := by positivity
    linarith

end RunsOfHomozygosity

section KingBettingEProcess

noncomputable def kingScore (φ0 : ℝ) (g : DipPair) : ℝ :=
  (kingNumObs g - φ0 * kingDenObs g) / 2

theorem abs_kingScore_le_one {φ0 : ℝ} (hφ0 : 0 ≤ φ0) (hφ1 : φ0 ≤ 1 / 2) (g : DipPair) :
    |kingScore φ0 g| ≤ 1 := by
  rcases g with ⟨g1, g2⟩
  fin_cases g1 <;> fin_cases g2 <;>
    simp only [kingScore, kingNumObs, kingDenObs, indHetShared, indOppHom, indHet1, indHet2] <;>
    norm_num <;>
    rw [abs_le] <;>
    constructor <;>
    linarith

theorem rejection_kingScore_cotterman {k0 k1 k2 p : ℝ} (φ0 : ℝ)
    (hk0 : 0 ≤ k0) (hk1 : 0 ≤ k1) (hk2 : 0 ≤ k2) (hsum : k0 + k1 + k2 = 1)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    rejection (cottermanLaw k0 k1 k2 p hk0 hk1 hk2 hsum hp0 hp1) (kingScore φ0) =
    2 * (cottermanKinship k1 k2 - φ0) * p * (1 - p) := by
  have hlin : rejection (cottermanLaw k0 k1 k2 p hk0 hk1 hk2 hsum hp0 hp1) (kingScore φ0) =
      (rejection (cottermanLaw k0 k1 k2 p hk0 hk1 hk2 hsum hp0 hp1) kingNumObs -
        φ0 * rejection (cottermanLaw k0 k1 k2 p hk0 hk1 hk2 hsum hp0 hp1) kingDenObs) / 2 := by
    unfold rejection kingScore
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun g _ => ?_
    ring
  rw [hlin, king_num_locus_expect, king_den_locus_expect]
  ring

noncomputable def cottermanMixtureLaw {ι : Type*} [Fintype ι] (k0 k1 k2 : ℝ)
    (w p : ι → ℝ) (hk0 : 0 ≤ k0) (hk1 : 0 ≤ k1) (hk2 : 0 ≤ k2) (hsum : k0 + k1 + k2 = 1)
    (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) : Law DipPair where
  mass g := ∑ i : ι, w i * cottermanMass k0 k1 k2 (p i) g
  nonneg g := Finset.sum_nonneg fun i _ =>
    mul_nonneg (hw0 i) (cottermanMass_nonneg hk0 hk1 hk2 (hp i).1 (hp i).2 g)
  total := by
    rw [Finset.sum_comm]
    calc
      ∑ i : ι, ∑ g : DipPair, w i * cottermanMass k0 k1 k2 (p i) g
        = ∑ i : ι, w i * ∑ g : DipPair, cottermanMass k0 k1 k2 (p i) g :=
            Finset.sum_congr rfl fun i _ => (Finset.mul_sum ..).symm
      _ = ∑ i : ι, w i * 1 := by
            simp_rw [sum_cottermanMass hsum]
      _ = 1 := by simp [hw1]

theorem rejection_kingScore_cottermanMixture {ι : Type*} [Fintype ι]
    {k0 k1 k2 : ℝ} (φ0 : ℝ) (w p : ι → ℝ)
    (hk0 : 0 ≤ k0) (hk1 : 0 ≤ k1) (hk2 : 0 ≤ k2) (hsum : k0 + k1 + k2 = 1)
    (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) :
    rejection (cottermanMixtureLaw k0 k1 k2 w p hk0 hk1 hk2 hsum hw0 hw1 hp) (kingScore φ0) =
    2 * (cottermanKinship k1 k2 - φ0) * ∑ i : ι, w i * p i * (1 - p i) := by
  unfold rejection cottermanMixtureLaw
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  have hterm : ∀ i : ι,
      ∑ g : DipPair, w i * cottermanMass k0 k1 k2 (p i) g * kingScore φ0 g =
      2 * (cottermanKinship k1 k2 - φ0) * (w i * p i * (1 - p i)) := by
    intro i
    calc
      ∑ g : DipPair, w i * cottermanMass k0 k1 k2 (p i) g * kingScore φ0 g
        = w i * rejection (cottermanLaw k0 k1 k2 (p i) hk0 hk1 hk2 hsum (hp i).1 (hp i).2)
            (kingScore φ0) := by
              unfold rejection cottermanLaw
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun g _ => ?_
              ring
      _ = w i * (2 * (cottermanKinship k1 k2 - φ0) * p i * (1 - p i)) := by
              rw [rejection_kingScore_cotterman]
      _ = 2 * (cottermanKinship k1 k2 - φ0) * (w i * p i * (1 - p i)) := by ring
  simp_rw [hterm, ← Finset.mul_sum]

noncomputable def kingBettingProcess (φ0 lam : ℝ) : ℕ → (ℕ → DipPair) → ℝ :=
  bettingProcess (kingScore φ0) lam

noncomputable def kingBettingTestSupermartingale {k0 k1 k2 p φ0 lam : ℝ}
    (hk0 : 0 ≤ k0) (hk1 : 0 ≤ k1) (hk2 : 0 ≤ k2) (hsum : k0 + k1 + k2 = 1)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hφ0 : 0 ≤ φ0) (hφ1 : φ0 ≤ 1 / 2) (hnull : cottermanKinship k1 k2 ≤ φ0)
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) :
    TestSupermartingale (coordFiltration DipPair)
      (iidStreamMeasure (cottermanLaw k0 k1 k2 p hk0 hk1 hk2 hsum hp0 hp1)) :=
  bettingProcess_testSupermartingale (cottermanLaw k0 k1 k2 p hk0 hk1 hk2 hsum hp0 hp1)
    (kingScore φ0) lam
    (fun g => one_add_mul_nonneg_of_abs_le_one
      (abs_le.mpr ⟨by linarith, hlam1⟩) (abs_kingScore_le_one hφ0 hφ1 g))
    (by
      rw [rejection_kingScore_cotterman]
      have h1p : 0 ≤ 1 - p := sub_nonneg.mpr hp1
      have hdiff : cottermanKinship k1 k2 - φ0 ≤ 0 := sub_nonpos.mpr hnull
      have hprod : 0 ≤ 2 * p * (1 - p) := by positivity
      have hrew : lam * (2 * (cottermanKinship k1 k2 - φ0) * p * (1 - p)) =
          lam * (2 * p * (1 - p)) * (cottermanKinship k1 k2 - φ0) := by ring
      rw [hrew]
      exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hlam0 hprod) hdiff)

noncomputable def kingBettingFiniteEValue {k0 k1 k2 p φ0 lam : ℝ}
    (hk0 : 0 ≤ k0) (hk1 : 0 ≤ k1) (hk2 : 0 ≤ k2) (hsum : k0 + k1 + k2 = 1)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hφ0 : 0 ≤ φ0) (hφ1 : φ0 ≤ 1 / 2) (hnull : cottermanKinship k1 k2 ≤ φ0)
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) (L : ℕ) :
    FiniteEValue (iid (cottermanLaw k0 k1 k2 p hk0 hk1 hk2 hsum hp0 hp1) L) :=
  bettingProcess_finiteEValue (cottermanLaw k0 k1 k2 p hk0 hk1 hk2 hsum hp0 hp1)
    (kingScore φ0) lam L
    (fun g => one_add_mul_nonneg_of_abs_le_one
      (abs_le.mpr ⟨by linarith, hlam1⟩) (abs_kingScore_le_one hφ0 hφ1 g))
    (by
      rw [rejection_kingScore_cotterman]
      have h1p : 0 ≤ 1 - p := sub_nonneg.mpr hp1
      have hdiff : cottermanKinship k1 k2 - φ0 ≤ 0 := sub_nonpos.mpr hnull
      have hprod : 0 ≤ 2 * p * (1 - p) := by positivity
      have hrew : lam * (2 * (cottermanKinship k1 k2 - φ0) * p * (1 - p)) =
          lam * (2 * p * (1 - p)) * (cottermanKinship k1 k2 - φ0) := by ring
      rw [hrew]
      exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hlam0 hprod) hdiff)

theorem kingBetting_composite_null_valid {k0 k1 k2 p φ0 lam : ℝ}
    (hk0 : 0 ≤ k0) (hk1 : 0 ≤ k1) (hk2 : 0 ≤ k2) (hsum : k0 + k1 + k2 = 1)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hφ0 : 0 ≤ φ0) (hφ1 : φ0 ≤ 1 / 2) (hnull : cottermanKinship k1 k2 ≤ φ0)
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) :
    let Q := cottermanLaw k0 k1 k2 p hk0 hk1 hk2 hsum hp0 hp1
    (∀ {α : ℝ}, 0 < α →
      (iidStreamMeasure Q).real
        {ω | ∃ t : ℕ, 1 / α ≤ kingBettingProcess φ0 lam t ω} ≤ α) ∧
    (∀ (τ : (ℕ → DipPair) → ℕ) {α : ℝ}, 0 < α →
      (iidStreamMeasure Q).real
        {ω | 1 / α ≤ kingBettingProcess φ0 lam (τ ω) ω} ≤ α) ∧
    (∀ L : ℕ, rejection (iid Q L) (bettingFiniteVal (kingScore φ0) lam L) ≤ 1) := by
  intro Q
  let M := kingBettingTestSupermartingale hk0 hk1 hk2 hsum hp0 hp1 hφ0 hφ1 hnull hlam0 hlam1
  refine ⟨fun {_α} hα => supermartingale_anytime_ville M hα,
    fun τ {_α} hα => supermartingale_anytime_ville_stopped M τ hα, fun L => ?_⟩
  exact (kingBettingFiniteEValue hk0 hk1 hk2 hsum hp0 hp1 hφ0 hφ1 hnull hlam0 hlam1 L).expect_le_one

theorem kingBetting_mixture_composite_null_valid {ι : Type*} [Fintype ι]
    {k0 k1 k2 φ0 lam : ℝ} (w p : ι → ℝ)
    (hk0 : 0 ≤ k0) (hk1 : 0 ≤ k1) (hk2 : 0 ≤ k2) (hsum : k0 + k1 + k2 = 1)
    (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1)
    (hφ0 : 0 ≤ φ0) (hφ1 : φ0 ≤ 1 / 2) (hnull : cottermanKinship k1 k2 ≤ φ0)
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) :
    let Q := cottermanMixtureLaw k0 k1 k2 w p hk0 hk1 hk2 hsum hw0 hw1 hp
    (∀ {α : ℝ}, 0 < α →
      (iidStreamMeasure Q).real
        {ω | ∃ t : ℕ, 1 / α ≤ kingBettingProcess φ0 lam t ω} ≤ α) ∧
    (∀ (τ : (ℕ → DipPair) → ℕ) {α : ℝ}, 0 < α →
      (iidStreamMeasure Q).real
        {ω | 1 / α ≤ kingBettingProcess φ0 lam (τ ω) ω} ≤ α) ∧
    (∀ L : ℕ, rejection (iid Q L) (bettingFiniteVal (kingScore φ0) lam L) ≤ 1) := by
  intro Q
  have hnonneg : ∀ g : DipPair, 0 ≤ 1 + lam * kingScore φ0 g :=
    fun g => one_add_mul_nonneg_of_abs_le_one
      (abs_le.mpr ⟨by linarith, hlam1⟩) (abs_kingScore_le_one hφ0 hφ1 g)
  have hdrift : lam * rejection Q (kingScore φ0) ≤ 0 := by
    dsimp only [Q]
    rw [rejection_kingScore_cottermanMixture]
    have hdiff : cottermanKinship k1 k2 - φ0 ≤ 0 := sub_nonpos.mpr hnull
    have hS : 0 ≤ ∑ i : ι, w i * p i * (1 - p i) :=
      Finset.sum_nonneg fun i _ =>
        mul_nonneg (mul_nonneg (hw0 i) (hp i).1) (sub_nonneg.mpr (hp i).2)
    have hrew : lam * (2 * (cottermanKinship k1 k2 - φ0) * ∑ i : ι, w i * p i * (1 - p i)) =
        lam * (2 * ∑ i : ι, w i * p i * (1 - p i)) * (cottermanKinship k1 k2 - φ0) := by ring
    rw [hrew]
    exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hlam0 (by linarith)) hdiff
  let M := bettingProcess_testSupermartingale Q (kingScore φ0) lam hnonneg hdrift
  refine ⟨fun {_α} hα => supermartingale_anytime_ville M hα,
    fun τ {_α} hα => supermartingale_anytime_ville_stopped M τ hα, fun L => ?_⟩
  exact (bettingProcess_finiteEValue Q (kingScore φ0) lam L hnonneg hdrift).expect_le_one

theorem kingBetting_pos_log_growth {k0 k1 k2 p φ0 : ℝ}
    (hk0 : 0 ≤ k0) (hk1 : 0 ≤ k1) (hk2 : 0 ≤ k2) (hsum : k0 + k1 + k2 = 1)
    (hp0 : 0 < p) (hp1 : p < 1)
    (hφ0 : 0 ≤ φ0) (hφ1 : φ0 ≤ 1 / 2) (halt : φ0 < cottermanKinship k1 k2) :
    let Q := cottermanLaw k0 k1 k2 p hk0 hk1 hk2 hsum hp0.le hp1.le
    let μ := rejection Q (kingScore φ0)
    let lam := μ / 2
    0 < μ ∧ 0 < lam ∧ lam ≤ 1 ∧
    (∀ g, 0 < 1 + lam * kingScore φ0 g) ∧
    0 < μ ^ 2 / 4 ∧
    μ ^ 2 / 4 ≤ rejection Q (fun g => Real.log (1 + lam * kingScore φ0 g)) ∧
    ∀ L : ℕ, (L : ℝ) * (μ ^ 2 / 4) ≤
      rejection (iid Q L) (fun ω => Real.log (bettingFiniteVal (kingScore φ0) lam L ω)) := by
  intro Q μ lam
  have hμ_pos : 0 < μ := by
    dsimp only [μ, Q]
    rw [rejection_kingScore_cotterman]
    have hdiff : 0 < cottermanKinship k1 k2 - φ0 := sub_pos.mpr halt
    have h1p : 0 < 1 - p := sub_pos.mpr hp1
    positivity
  have hZ : ∀ g : DipPair, |kingScore φ0 g| ≤ 1 := abs_kingScore_le_one hφ0 hφ1
  have hkelly := bettingProcess_kelly_log_growth Q hZ hμ_pos.ne'
  have hμ_le : μ ≤ 1 := (abs_le.mp (abs_rejection_le_one Q hZ)).2
  exact ⟨hμ_pos, by dsimp only [lam]; linarith, by dsimp only [lam]; linarith,
    fun g => (hkelly.1 g).2, hkelly.2.1, hkelly.2.2.1, hkelly.2.2.2⟩

def kingScoreRat (φ0 : ℚ) (g : DipPair) : ℚ :=
  ((if g.1 = 1 ∧ g.2 = 1 then (1 : ℚ) else 0) -
   2 * (if (g.1 = 0 ∧ g.2 = 2) ∨ (g.1 = 2 ∧ g.2 = 0) then (1 : ℚ) else 0) -
   φ0 * ((if g.1 = 1 then (1 : ℚ) else 0) + (if g.2 = 1 then (1 : ℚ) else 0))) / 2

theorem kingScoreRat_cast (φ0 : ℚ) (g : DipPair) :
    (kingScoreRat φ0 g : ℝ) = kingScore (φ0 : ℝ) g := by
  rcases g with ⟨g1, g2⟩
  fin_cases g1 <;> fin_cases g2 <;>
    simp only [kingScoreRat, kingScore, kingNumObs, kingDenObs, indHetShared, indOppHom,
      indHet1, indHet2] <;>
    norm_num

def evalKingBettingRat (φ0 lam : ℚ) (obs : List DipPair) : RatInterval :=
  evalBettingWealthRat (obs.map fun g => (lam, RatInterval.point (kingScoreRat φ0 g)))

theorem evalKingBettingRat_ofFn_mem {L : ℕ} (φ0 lam : ℚ) (obs : Fin L → DipPair) :
    (evalKingBettingRat φ0 lam (List.ofFn obs)).containsReal
      (bettingFiniteVal (kingScore (φ0 : ℝ)) (lam : ℝ) L obs) := by
  unfold evalKingBettingRat bettingFiniteVal
  rw [List.map_ofFn]
  have hmem := evalBettingWealthRat_ofFn_mem
    (fun t : Fin L => (lam, RatInterval.point (kingScoreRat φ0 (obs t))))
    (fun t : Fin L => (kingScoreRat φ0 (obs t) : ℝ))
    (fun t : Fin L => RatInterval.point_mem (kingScoreRat φ0 (obs t)))
  simpa only [kingScoreRat_cast, Function.comp_def] using hmem

theorem kingBetting_computable_ball_confidence_set_sound {L : ℕ}
    {k0 k1 k2 p : ℝ} (hk0 : 0 ≤ k0) (hk1 : 0 ≤ k1) (hk2 : 0 ≤ k2)
    (hsum : k0 + k1 + k2 = 1) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {φ0 lam α δ : ℚ} (hφ0 : 0 ≤ φ0) (hφ1 : φ0 ≤ 1 / 2)
    (hnull : cottermanKinship k1 k2 ≤ (φ0 : ℝ))
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) (hα : 0 ≤ α)
    (P : Law (Fin L → DipPair))
    (hTV : totalVariation P
      (iid (cottermanLaw k0 k1 k2 p hk0 hk1 hk2 hsum hp0 hp1) L) ≤ (δ : ℝ)) :
    1 - (α : ℝ) ≤
      probability P (fun obs =>
        decideConfidenceSetMembershipRat α δ (evalKingBettingRat φ0 lam (List.ofFn obs)) = true) ∧
    probability P (fun obs =>
      decideConfidenceSetRejectionRat α δ (evalKingBettingRat φ0 lam (List.ofFn obs)) = true) ≤
      (α : ℝ) := by
  have hφ0R : (0 : ℝ) ≤ (φ0 : ℝ) := Rat.cast_nonneg.mpr hφ0
  have hφ1R : (φ0 : ℝ) ≤ 1 / 2 := by
    have h := Rat.cast_le (K := ℝ).mpr hφ1
    simpa using h
  have hlam0R : (0 : ℝ) ≤ (lam : ℝ) := Rat.cast_nonneg.mpr hlam0
  have hlam1R : (lam : ℝ) ≤ 1 := by
    have h := Rat.cast_le (K := ℝ).mpr hlam1
    simpa using h
  let fev := kingBettingFiniteEValue hk0 hk1 hk2 hsum hp0 hp1 hφ0R hφ1R hnull hlam0R hlam1R L
  exact computable_ball_confidence_set_sound
    (fun (_ : Unit) => bettingFiniteVal (kingScore (φ0 : ℝ)) (lam : ℝ) L)
    (fun (_ : Unit) obs => evalKingBettingRat φ0 lam (List.ofFn obs))
    P (iid (cottermanLaw k0 k1 k2 p hk0 hk1 hk2 hsum hp0 hp1) L) (θ := ())
    (fun obs => evalKingBettingRat_ofFn_mem φ0 lam obs)
    fev.nonneg fev.expect_le_one hα hTV

theorem kingBetting_mixture_computable_ball_confidence_set_sound {ι : Type*} [Fintype ι] {L : ℕ}
    {k0 k1 k2 : ℝ} (w p : ι → ℝ)
    (hk0 : 0 ≤ k0) (hk1 : 0 ≤ k1) (hk2 : 0 ≤ k2) (hsum : k0 + k1 + k2 = 1)
    (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1)
    {φ0 lam α δ : ℚ} (hφ0 : 0 ≤ φ0) (hφ1 : φ0 ≤ 1 / 2)
    (hnull : cottermanKinship k1 k2 ≤ (φ0 : ℝ))
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) (hα : 0 ≤ α)
    (P : Law (Fin L → DipPair))
    (hTV : totalVariation P
      (iid (cottermanMixtureLaw k0 k1 k2 w p hk0 hk1 hk2 hsum hw0 hw1 hp) L) ≤ (δ : ℝ)) :
    1 - (α : ℝ) ≤
      probability P (fun obs =>
        decideConfidenceSetMembershipRat α δ (evalKingBettingRat φ0 lam (List.ofFn obs)) = true) ∧
    probability P (fun obs =>
      decideConfidenceSetRejectionRat α δ (evalKingBettingRat φ0 lam (List.ofFn obs)) = true) ≤
      (α : ℝ) := by
  have hφ0R : (0 : ℝ) ≤ (φ0 : ℝ) := Rat.cast_nonneg.mpr hφ0
  have hφ1R : (φ0 : ℝ) ≤ 1 / 2 := by
    have h := Rat.cast_le (K := ℝ).mpr hφ1
    simpa using h
  have hlam0R : (0 : ℝ) ≤ (lam : ℝ) := Rat.cast_nonneg.mpr hlam0
  have hlam1R : (lam : ℝ) ≤ 1 := by
    have h := Rat.cast_le (K := ℝ).mpr hlam1
    simpa using h
  let Q := cottermanMixtureLaw k0 k1 k2 w p hk0 hk1 hk2 hsum hw0 hw1 hp
  have hnonneg : ∀ g : DipPair, 0 ≤ 1 + (lam : ℝ) * kingScore (φ0 : ℝ) g :=
    fun g => one_add_mul_nonneg_of_abs_le_one
      (abs_le.mpr ⟨by linarith, hlam1R⟩) (abs_kingScore_le_one hφ0R hφ1R g)
  have hdrift : (lam : ℝ) * rejection Q (kingScore (φ0 : ℝ)) ≤ 0 := by
    dsimp only [Q]
    rw [rejection_kingScore_cottermanMixture]
    have hdiff : cottermanKinship k1 k2 - (φ0 : ℝ) ≤ 0 := sub_nonpos.mpr hnull
    have hS : 0 ≤ ∑ i : ι, w i * p i * (1 - p i) :=
      Finset.sum_nonneg fun i _ =>
        mul_nonneg (mul_nonneg (hw0 i) (hp i).1) (sub_nonneg.mpr (hp i).2)
    have hrew : (lam : ℝ) *
        (2 * (cottermanKinship k1 k2 - (φ0 : ℝ)) * ∑ i : ι, w i * p i * (1 - p i)) =
        (lam : ℝ) * (2 * ∑ i : ι, w i * p i * (1 - p i)) *
          (cottermanKinship k1 k2 - (φ0 : ℝ)) := by ring
    rw [hrew]
    exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hlam0R (by linarith)) hdiff
  let fev := bettingProcess_finiteEValue Q (kingScore (φ0 : ℝ)) (lam : ℝ) L hnonneg hdrift
  exact computable_ball_confidence_set_sound
    (fun (_ : Unit) => bettingFiniteVal (kingScore (φ0 : ℝ)) (lam : ℝ) L)
    (fun (_ : Unit) obs => evalKingBettingRat φ0 lam (List.ofFn obs))
    P (iid Q L) (θ := ())
    (fun obs => evalKingBettingRat_ofFn_mem φ0 lam obs)
    fev.nonneg fev.expect_le_one hα hTV

theorem witness_king_betting_rejects_unrelated :
    decideConfidenceSetRejectionRat (1 / 20) (1 / 100)
      (evalKingBettingRat 0 1
        [(1, 1), (1, 1), (0, 0), (1, 1), (1, 1),
         (1, 1), (1, 1), (2, 2), (1, 1), (1, 1)]) = true := by
  decide +kernel

end KingBettingEProcess

end Rhone.Statistics.Gwas.Kinship
