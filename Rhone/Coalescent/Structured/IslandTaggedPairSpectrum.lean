/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.Structured.IslandTaggedParentNonidentifiability

/-! # The tagged path law does not identify the finite killed-pair spectrum

The rows sum over all distinct physical parent pairs, classified by whether the
parents share a deme. Each row is independent of the particular starting pair
within its class. -/

@[expose] public section
noncomputable section
namespace Rhone.Coalescent.IslandTaggedPairSpectrum

open Finset MeasureTheory Rhone.MarkovChain WrightFisherIslandIbd
open IslandTaggedParentNonidentifiability

/-- Class zero means same deme and class one means different demes. -/
def demeClass (x y : Copy) : Fin 2 := if x.1 = y.1 then 0 else 1

def inClass (j : Fin 2) (p q : Copy) : ℝ :=
  if p ≠ q ∧ demeClass p q = j then 1 else 0

def classMass (K : FinChain (Copy × Copy)) (x y : Copy) (j : Fin 2) : ℝ :=
  ∑ p, ∑ q, K.P (x,y) (p,q) * inClass j p q

private theorem wf_class_mass (K : ParentKernel Copy) {x y : Copy} (h : x ≠ y) (j : Fin 2) :
    classMass (backwardChain K) x y j = ∑ p, ∑ q, K.mass x p * K.mass y q * inClass j p q := by
  simp only [classMass, backward_distinct_row K h]

private theorem permutation_class (x y : Copy) (j : Fin 2) :
    classMass (permutationChain ancestralPair) x y j =
      (∑ b : Copy, inClass j (permute b x) (permute b y)) / 4 := by
  unfold classMass permutationChain
  simp only [sum_mul]
  conv_lhs => enter [2,p]; rw [sum_comm]
  rw [sum_comm, sum_div]
  apply sum_congr rfl
  intro b _
  have hs (p q : Copy) :
      (if ancestralPair (permute b) (x,y) = (p,q) then (1 / 4 : ℝ) else 0) * inClass j p q =
      if p = permute b x then (if q = permute b y then inClass j p q / 4 else 0) else 0 := by
    by_cases hp : p = permute b x <;> by_cases hq : q = permute b y <;>
      simp [ancestralPair, Prod.mk.injEq, hp, hq, Ne.symm, div_eq_mul_inv, mul_comm, eq_comm]
  simp_rw [hs]
  simp

private theorem permutation_preserves_class (b x y : Copy) (j : Fin 2) :
    inClass j (permute b x) (permute b y) = inClass j x y := by
  have he : permute b x = permute b y ↔ x = y := by
    constructor
    · rcases x with ⟨i,k⟩
      rcases y with ⟨i',l⟩
      intro h
      have hi : i = i' := congrArg Prod.fst h
      subst i'
      have hk := congrArg Prod.snd h
      simpa [permute, Prod.ext_iff] using hk
    · rintro rfl
      rfl
  have hn : permute b x ≠ permute b y ↔ x ≠ y := not_congr he
  have hclass : demeClass (permute b x) (permute b y) = demeClass x y := rfl
  have same : (permute b x ≠ permute b y ∧ demeClass (permute b x) (permute b y) = j) ↔
      (x ≠ y ∧ demeClass x y = j) := and_congr hn (by rw [hclass])
  unfold inClass
  by_cases h : x ≠ y ∧ demeClass x y = j
  · rw [ite_eq_left (same.mpr h), ite_eq_left h]
  · rw [ite_eq_right (fun hl => h (same.mp hl)), ite_eq_right h]

def wfMatrix : Matrix (Fin 2) (Fin 2) ℝ := ![![25/64,14/64],![7/64,50/64]]
def mixedMatrix : Matrix (Fin 2) (Fin 2) ℝ := ![![21/32,6/32],![3/32,26/32]]

set_option maxHeartbeats 1200000 in
private theorem wf_entries {x y : Copy} (h : x ≠ y) (j : Fin 2) :
    classMass (backwardChain independentParent) x y j = wfMatrix (demeClass x y) j ∧
    classMass (backwardChain activeParent) x y j =
      (![![5/16,6/16],![3/16,10/16]] : Matrix (Fin 2) (Fin 2) ℝ) (demeClass x y) j := by
  rw [wf_class_mass independentParent h, wf_class_mass activeParent h]
  rcases x with ⟨i,k⟩
  rcases y with ⟨l,m⟩
  fin_cases i <;> fin_cases l <;> fin_cases j <;>
    norm_num [Fintype.sum_prod_type, Fin.sum_univ_two, wfMatrix, independentParent, activeParent,
      IslandTaggedParentNonidentifiability.wfRow, demeClass, inClass, Prod.ext_iff]

/-- Both killed pair chains lump exactly on the two deme classes. -/
theorem killed_pair_matrices {x y : Copy} (h : x ≠ y) (j : Fin 2) :
    classMass (backwardChain independentParent) x y j = wfMatrix (demeClass x y) j ∧
    classMass pairMixture x y j = mixedMatrix (demeClass x y) j := by
  obtain ⟨h1,h2⟩ := wf_entries h j
  refine ⟨h1, ?_⟩
  have hm : classMass pairMixture x y j =
      (classMass (permutationChain ancestralPair) x y j +
        classMass (backwardChain activeParent) x y j) / 2 := by
    unfold classMass pairMixture fairMix
    simp only [div_mul_eq_mul_div, add_mul, ← sum_div, sum_add_distrib]
  rw [hm, h2, permutation_class]
  simp only [permutation_preserves_class, sum_const, card_univ, Fintype.card_prod, Fintype.card_fin]
  have hI : inClass j x y = (if demeClass x y = j then 1 else 0) := by simp [inClass, h]
  rw [hI]
  generalize demeClass x y = i
  fin_cases i <;> fin_cases j <;> norm_num [mixedMatrix]

/-- A killed-pair multiplier is a root of the ordinary two-by-two characteristic determinant. -/
def characteristic (A : Matrix (Fin 2) (Fin 2) ℝ) (r : ℝ) : ℝ :=
  (r - A 0 0) * (r - A 1 1) - A 0 1 * A 1 0

theorem characteristic_eq_det (A : Matrix (Fin 2) (Fin 2) ℝ) (r : ℝ) :
    characteristic A r = (r • (1 : Matrix (Fin 2) (Fin 2) ℝ) - A).det := by
  simp [Matrix.det_fin_two, characteristic]

/-- The larger roots have disjoint rational brackets. Every eigenvalue of either
concrete matrix differs from every eigenvalue of the other. -/
theorem separated_spectra :
    let a := (75 + Real.sqrt 1017) / 128
    let b := (47 + Real.sqrt 97) / 64
    characteristic wfMatrix a = 0 ∧ characteristic mixedMatrix b = 0 ∧
    a < 7 / 8 ∧ 7 / 8 < b ∧
    (∀ r, characteristic wfMatrix r = 0 → r ≤ a) ∧
    (∀ r, characteristic mixedMatrix r = 0 → r ≤ b) ∧
    (∀ r, characteristic wfMatrix r = 0 → characteristic mixedMatrix r ≠ 0) := by
  dsimp only
  have ha := Real.sq_sqrt (show (0:ℝ) ≤ 1017 by norm_num)
  have hb := Real.sq_sqrt (show (0:ℝ) ≤ 97 by norm_num)
  have hrA := Real.sqrt_nonneg 1017
  have hrB := Real.sqrt_nonneg 97
  norm_num [characteristic, wfMatrix, mixedMatrix]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · nlinarith
  · nlinarith
  · nlinarith [sq_nonneg (Real.sqrt 1017 - 37)]
  · by_contra! hn
    nlinarith only [hb, mul_nonneg (show 0 ≤ Real.sqrt 97 + 9 by positivity)
      (show 0 ≤ 9 - Real.sqrt 97 by linarith)]
  · intro r hr
    by_contra! hn
    nlinarith [mul_pos (show 0 < 128*r - 75 - Real.sqrt 1017 by linarith)
      (show 0 < 128*r - 75 + Real.sqrt 1017 by linarith)]
  · intro r hr
    by_contra! hn
    nlinarith [mul_pos (show 0 < 64*r - 47 - Real.sqrt 97 by linarith)
      (show 0 < 64*r - 47 + Real.sqrt 97 by linarith)]
  · intro r h1 h2
    have e : r = 15/19 := by nlinarith
    norm_num [e] at h1

/-- From the complete physical tagged path laws, no statistic can recover the
largest real eigenvalue of the transient pair kernel in both populations. -/
theorem no_dominant_pair_multiplier_statistic :
    ¬ ∃ F : (Copy → Measure (ℕ → Copy)) → ℝ,
      IsGreatest {r | characteristic wfMatrix r = 0} (F (taggedWF independentParent).pathLaw) ∧
      IsGreatest {r | characteristic mixedMatrix r = 0} (F taggedMixture.pathLaw) := by
  rintro ⟨F, ha, hb⟩
  obtain ⟨_, _, _, _, _, _, hdisjoint⟩ := separated_spectra
  rw [funext tagged_path_eq] at hb
  exact hdisjoint _ ha.1 hb.1

end Rhone.Coalescent.IslandTaggedPairSpectrum
