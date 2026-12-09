/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.MarkovChain.Diploid.FiniteHardyWeinberg
public import Mathlib.Algebra.Polynomial.Coeff

/-!
# Hardy–Weinberg genotype counts conditional on the allele count

Source: ewens2004, sec. 1.2; wigginton_cutler_abecasis2005, pp. 887–889. -/

@[expose] public section

namespace Rhone.Statistics.HardyWeinbergExact

open Finset MeasureTheory Rhone.MarkovChain Polynomial
open scoped ENNReal

def alleleCopies {N : ℕ} (b : AlleleCounts N 3) : ℕ := 2 * b.val 0 + b.val 1

def pairingWeight {N : ℕ} (b : AlleleCounts N 3) : ℕ :=
  Nat.multinomial (univ : Finset (Fin 3)) b.val * 2 ^ b.val 1

theorem pairing_weight_sum (N j : ℕ) :
    (∑ b : AlleleCounts N 3, if alleleCopies b = j then pairingWeight b else 0) =
      (2*N).choose j := by
  classical
  let w : Fin 3 → Polynomial ℕ :=
    ![monomial 2 1, monomial 1 2, monomial 0 1]
  have hsum : (∑ i, w i) = (X + 1) ^ 2 := by
    simp only [w, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, ← C_mul_X_pow_eq_monomial]
    norm_num
    ring
  have hp := Finset.sum_pow_eq_sum_piAntidiag (univ : Finset (Fin 3)) w N
  rw [← Finset.sum_coe_sort (Finset.piAntidiag (univ : Finset (Fin 3)) N)] at hp
  have hcoef (b : AlleleCounts N 3) :
      ((Nat.multinomial univ b.val : Polynomial ℕ) * ∏ i, w i ^ b.val i).coeff j =
        if alleleCopies b = j then pairingWeight b else 0 := by
    rw [show (Nat.multinomial univ b.val : Polynomial ℕ) =
        C (Nat.multinomial univ b.val : ℕ) by simp, Polynomial.coeff_C_mul]
    rw [Fin.prod_univ_three]
    change Nat.multinomial univ b.val *
      (((monomial 2 1 : Polynomial ℕ) ^ b.val 0 * monomial 1 2 ^ b.val 1 *
        monomial 0 1 ^ b.val 2).coeff j) = _
    simp only [Polynomial.monomial_pow, Polynomial.monomial_mul_monomial,
      one_pow, one_mul, zero_mul, add_zero, mul_one, Polynomial.coeff_monomial,
      alleleCopies, pairingWeight]
    by_cases hj : 2 * b.val 0 + b.val 1 = j <;> simp [hj]
  have hch := Polynomial.coeff_X_add_one_pow ℕ (2*N) j
  simp only [Nat.cast_id] at hch
  rw [← hch, pow_mul, ← hsum, hp, Polynomial.finsetSum_coeff]
  exact Finset.sum_congr rfl fun b _ => (hcoef b).symm

theorem genotype_mass_factors (μ : Measure (Fin 2)) [IsProbabilityMeasure μ] (N : ℕ)
    (b : AlleleCounts N 3) :
    Measure.pi (fun _ : Fin N => μ.prod μ)
        {z | wfAlleleAllocationCounts N 3 (fun i => diploidZygoteClass (z i)) = b} =
      (pairingWeight b : ℝ≥0∞) * (μ {0}) ^ alleleCopies b *
        (1 - μ {0}) ^ (2*N - alleleCopies b) := by
  have hc := b.sum
  rw [Fin.sum_univ_three] at hc
  have hdeg : 2*N - alleleCopies b = b.val 1 + 2*b.val 2 := by
    unfold alleleCopies
    omega
  rw [hardyWeinberg_finite_zygote_counts, hdeg, Fin.prod_univ_three]
  change _ * (((μ {0})^2) ^ b.val 0 *
    (2 * μ {0} * (1-μ {0})) ^ b.val 1 * ((1-μ {0})^2) ^ b.val 2) = _
  simp only [alleleCopies, pairingWeight, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
    pow_add, pow_mul, mul_pow]
  ring

noncomputable def counts {N : ℕ} (z : Fin N → Fin 2 × Fin 2) : AlleleCounts N 3 :=
  wfAlleleAllocationCounts N 3 (fun i => diploidZygoteClass (z i))

noncomputable def stratum (N j : ℕ) : Finset (AlleleCounts N 3) := by
  classical
  exact univ.filter (fun b => alleleCopies b = j)

theorem mem_stratum {N j : ℕ} {b : AlleleCounts N 3} :
    b ∈ stratum N j ↔ alleleCopies b = j := by classical simp [stratum]

theorem allele_count_mass (μ : Measure (Fin 2)) [IsProbabilityMeasure μ] (N j : ℕ) :
    Measure.pi (fun _ : Fin N => μ.prod μ) (counts ⁻¹' ↑(stratum N j)) =
      ((2*N).choose j : ℝ≥0∞) * ((μ {0}) ^ j * (1 - μ {0}) ^ (2*N-j)) := by
  classical
  rw [← sum_measure_preimage_singleton (stratum N j) (fun _ _ => Set.Finite.measurableSet
    (Set.toFinite _))]
  have hw : ∑ b ∈ stratum N j, pairingWeight b = (2*N).choose j := by
    simpa [stratum, sum_filter] using pairing_weight_sum N j
  rw [← hw, Nat.cast_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun b hb => ?_
  change Measure.pi (fun _ : Fin N => μ.prod μ)
      {z | wfAlleleAllocationCounts N 3 (fun i => diploidZygoteClass (z i)) = b} = _
  rw [genotype_mass_factors, mem_stratum.mp hb, mul_assoc]

theorem conditional_genotype_probability (μ : Measure (Fin 2)) [IsProbabilityMeasure μ]
    {N j : ℕ} (b : AlleleCounts N 3) (hb : alleleCopies b = j)
    (hobs : Measure.pi (fun _ : Fin N => μ.prod μ) (counts ⁻¹' ↑(stratum N j)) ≠ 0) :
    (ProbabilityTheory.cond (Measure.pi (fun _ : Fin N => μ.prod μ)) (counts ⁻¹' ↑(stratum N j)))
        (counts ⁻¹' {b}) =
      (pairingWeight b : ℝ≥0∞) / ((2*N).choose j : ℝ≥0∞) := by
  classical
  let f := (μ {0}) ^ j * (1 - μ {0}) ^ (2*N-j)
  have hfn : f ≠ 0 := by
    intro hf
    apply hobs
    rw [allele_count_mass]
    change _ * f = 0
    rw [hf, mul_zero]
  have hft : f ≠ ⊤ := by
    dsimp [f]
    finiteness
  rw [ProbabilityTheory.cond_apply (Set.toFinite _).measurableSet,
    Set.inter_eq_right.mpr (Set.preimage_mono (Set.singleton_subset_iff.mpr (mem_stratum.mpr hb))),
    allele_count_mass]
  change (_ * f)⁻¹ * Measure.pi (fun _ : Fin N => μ.prod μ)
    {z | wfAlleleAllocationCounts N 3 (fun i => diploidZygoteClass (z i)) = b} = _
  rw [genotype_mass_factors, hb, mul_assoc, mul_comm (_ * f)⁻¹, ← div_eq_mul_inv]
  exact ENNReal.mul_div_mul_right _ _ hfn hft

theorem heterozygote_count_determines_table {N : ℕ} {b c : AlleleCounts N 3}
    (ha : alleleCopies b = alleleCopies c) (hh : b.val 1 = c.val 1) : b = c := by
  have hb := b.sum
  have hc := c.sum
  rw [Fin.sum_univ_three] at hb hc
  unfold alleleCopies at ha
  apply Subtype.ext
  funext i
  fin_cases i
  · change b.val 0 = c.val 0
    omega
  · exact hh
  · change b.val 2 = c.val 2
    omega

noncomputable def exactPValue {N : ℕ} (j : ℕ) (b : AlleleCounts N 3) : ℝ≥0∞ :=
  ∑ a ∈ (stratum N j).filter (fun a => pairingWeight a ≤ pairingWeight b),
    (pairingWeight a : ℝ≥0∞) / ((2*N).choose j : ℝ≥0∞)

noncomputable def rejectionSet (N j : ℕ) (α : ℝ≥0∞) : Finset (AlleleCounts N 3) :=
  (stratum N j).filter (fun a => exactPValue j a ≤ α)

theorem exact_test_size (μ : Measure (Fin 2)) [IsProbabilityMeasure μ] (N j : ℕ)
    (hobs : Measure.pi (fun _ : Fin N => μ.prod μ) (counts ⁻¹' ↑(stratum N j)) ≠ 0)
    (α : ℝ≥0∞) :
    (ProbabilityTheory.cond (Measure.pi (fun _ : Fin N => μ.prod μ)) (counts ⁻¹' ↑(stratum N j)))
        (counts ⁻¹' ↑(rejectionSet N j α)) ≤ α := by
  classical
  let R := rejectionSet N j α
  have hm {b : AlleleCounts N 3} (hb : b ∈ R) : b ∈ stratum N j ∧ exactPValue j b ≤ α :=
    mem_filter.mp hb
  rw [← sum_measure_preimage_singleton R (fun _ _ => (Set.toFinite _).measurableSet)]
  by_cases hR : R.Nonempty
  · let I := R.image pairingWeight
    have hI : I.Nonempty := hR.image _
    obtain ⟨b, hb, hmax⟩ := mem_image.mp (I.max'_mem hI)
    refine le_trans ?_ (hm hb).2
    calc
      _ = ∑ a ∈ R, (pairingWeight a : ℝ≥0∞) / ((2*N).choose j : ℝ≥0∞) :=
        Finset.sum_congr rfl fun a ha => conditional_genotype_probability μ a
          (mem_stratum.mp (hm ha).1) hobs
      _ ≤ exactPValue j b := by
        apply Finset.sum_le_sum_of_subset
        intro a ha
        apply mem_filter.mpr
        exact ⟨(hm ha).1, hmax.symm ▸ le_max' I _ (mem_image_of_mem _ ha)⟩
  · rw [not_nonempty_iff_eq_empty.mp hR, Finset.sum_empty]
    exact bot_le

end Rhone.Statistics.HardyWeinbergExact
