/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Rhone.Statistics.QuantitativeGenetics.InfinitesimalPedigreeLimit
/-!
# The full trait vector in the infinitesimal pedigree limit

Source: barton_etheridge_veber2017, sec. 3.1. -/
@[expose] public section
open MeasureTheory ProbabilityTheory Rhone.Combinatorics Filter Topology
open scoped ENNReal

namespace Rhone.Statistics

variable {n : ℕ}

noncomputable def traitTransmission (P : Pedigree n) (i k : Fin n) : ℝ :=
  (if i = k then 1 else 0) +
    match _h : P.parents i with
    | none => 0
    | some p => (traitTransmission P p.1 k + traitTransmission P p.2 k) / 2
termination_by i.val
decreasing_by
  · exact (P.parents_lt i p (by assumption)).1
  · exact (P.parents_lt i p (by assumption)).2

noncomputable def reconstructTrait (P : Pedigree n) (r : Fin n → ℝ) (i : Fin n) : ℝ :=
  ∑ k, traitTransmission P i k * r k

theorem reconstructTrait_founder (P : Pedigree n) (r : Fin n → ℝ) {i : Fin n}
    (h : P.parents i = none) : reconstructTrait P r i = r i := by
  classical
  unfold reconstructTrait
  calc
    _ = ∑ k : Fin n, (if i = k then 1 else 0) * r k := by
      apply Finset.sum_congr rfl
      intro k _
      rw [traitTransmission, h, add_zero]
    _ = r i := by simp [ite_mul]

theorem reconstructTrait_child (P : Pedigree n) (r : Fin n → ℝ) {i : Fin n}
    {p : Fin n × Fin n} (h : P.parents i = some p) :
    reconstructTrait P r i = r i +
      (reconstructTrait P r p.1 + reconstructTrait P r p.2) / 2 := by
  classical
  calc
    _ = ∑ k, ((if i = k then 1 else 0) +
        (traitTransmission P p.1 k + traitTransmission P p.2 k) / 2) * r k := by
      apply Finset.sum_congr rfl
      intro k _
      rw [traitTransmission, h]
    _ = _ := by
      simp [reconstructTrait, add_mul, Finset.sum_add_distrib, ite_mul, div_mul_eq_mul_div,
        ← Finset.sum_div]

theorem reconstructTrait_segregationResidual (P : Pedigree n) (z : Fin n → ℝ) :
    reconstructTrait P (segregationResidual P z) = z := by
  funext i
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    cases h : P.parents i with
    | none => simp [reconstructTrait_founder P _ h, segregationResidual, h]
    | some p =>
      have hp := P.parents_lt i p h
      rw [reconstructTrait_child P _ h, ih p.1 hp.1, ih p.2 hp.2]
      simp [segregationResidual, h]

theorem segregationResidual_reconstructTrait (P : Pedigree n) (r : Fin n → ℝ) :
    segregationResidual P (reconstructTrait P r) = r := by
  funext i
  cases h : P.parents i with
  | none => simp [segregationResidual, h, reconstructTrait_founder P _ h]
  | some p => simp [segregationResidual, h, reconstructTrait_child P _ h]

theorem continuous_reconstructTrait (P : Pedigree n) : Continuous (reconstructTrait P) := by
  apply continuous_pi
  intro i
  unfold reconstructTrait
  fun_prop

theorem infinitesimal_pedigree_traits_tendsto_gaussian {ν : Measure ℝ} (P : Pedigree n)
    [IsProbabilityMeasure ν] (hν : MemLp id 2 ν)
    (g : BoundedContinuousFunction (Fin n → ℝ) ℝ) :
    Tendsto (fun M : ℕ => ∫ ω, g (traitDeviation P (∫ y, y ∂ν) M ω)
        ∂(genomeLaw n ν M))
      atTop (𝓝 (∫ z, g (reconstructTrait P z) ∂(Measure.pi fun i =>
        gaussianReal 0 (segregationVariance P (variance id ν) i).toNNReal))) := by
  have h := infinitesimal_pedigree_tendsto_gaussian P ν hν
    (g.compContinuous ⟨reconstructTrait P, continuous_reconstructTrait P⟩)
  change Tendsto
    (fun M : ℕ => ∫ ω, g (reconstructTrait P (segregationResidual P
      (traitDeviation P (∫ y, y ∂ν) M ω))) ∂(genomeLaw n ν M))
    atTop (𝓝 (∫ z, g (reconstructTrait P z) ∂(Measure.pi fun i =>
      gaussianReal 0 (segregationVariance P (variance id ν) i).toNNReal))) at h
  simpa only [reconstructTrait_segregationResidual] using h

theorem traitTransmission_covariance (P : Pedigree n) (ν : Measure ℝ)
    [IsProbabilityMeasure ν] (hν : MemLp id 2 ν) (a b : Fin n) :
    ∑ k, traitTransmission P a k * traitTransmission P b k *
        segregationVariance P (variance id ν) k =
      variance id ν * identityByDescent P a b := by
  classical
  let m := ∫ x, x ∂ν
  let R := fun (k : Fin n) (ω : (Fin n → ℝ) × (Fin n → Bool)) =>
    locusSegregationResidual P m ω.1 ω.2 k
  let S := fun (i : Fin n) (ω : (Fin n → ℝ) × (Fin n → Bool)) =>
    locusTraitDeviation P m ω.1 ω.2 i
  have hreconstruct (i : Fin n) (ω : (Fin n → ℝ) × (Fin n → Bool)) :
      S i ω = ∑ k, traitTransmission P i k * R k ω :=
    (congrFun (reconstructTrait_segregationResidual P (locusTraitDeviation P m ω.1 ω.2)) i).symm
  have hsum : (fun ω => S a ω * S b ω) = fun ω =>
      ∑ i, ∑ j, (traitTransmission P a i * traitTransmission P b j) * (R i ω * R j ω) := by
    funext ω
    rw [hreconstruct a ω, hreconstruct b ω, Finset.sum_mul]
    simp only [Finset.mul_sum]
    congr 1
    ext i
    congr 1
    ext j
    ring
  have hmem (i : Fin n) : MemLp (R i) 2 (locusLaw n ν) :=
    locus_residual_memLp P ν hν m i
  have hint (i j : Fin n) : Integrable
      (fun ω => (traitTransmission P a i * traitTransmission P b j) * (R i ω * R j ω))
        (locusLaw n ν) := ((hmem i).integrable_mul (hmem j)).const_mul _
  have hcross := inherited_trait_cross P ν hν a b
  change (∫ ω, S a ω * S b ω ∂(locusLaw n ν)) = _ at hcross
  rw [hsum, integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hint i j))]
    at hcross
  simpa only [integral_finsetSum _ (fun j _ => hint _ j), integral_const_mul,
    R, m, locus_residual_cross_diagonal P ν hν, mul_ite, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true] using hcross

theorem reconstructed_gaussian_projection (P : Pedigree n) (v : ℝ) (hv : 0 ≤ v)
    (t : Fin n → ℝ) :
    HasLaw (fun z : Fin n → ℝ => ∑ i, t i * reconstructTrait P z i)
      (gaussianReal 0 (∑ k, (∑ i, t i * traitTransmission P i k)^2 *
        segregationVariance P v k).toNNReal)
      (Measure.pi fun k => gaussianReal 0 (segregationVariance P v k).toNNReal) := by
  let u := fun k => ∑ i, t i * traitTransmission P i k
  have hproj (z : Fin n → ℝ) :
      (∑ i, t i * reconstructTrait P z i) = ∑ k, u k * z k := by
    simp only [reconstructTrait, Finset.mul_sum, u, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
  simp_rw [hproj]
  convert gaussian_product_projection_law (fun k => (segregationVariance P v k).toNNReal) u
    using 2
  congr 2
  funext k
  rw [Real.coe_toNNReal _ (segregationVariance_nonneg P hv k)]

theorem reconstructed_gaussian_projection_ibd (P : Pedigree n) (ν : Measure ℝ)
    [IsProbabilityMeasure ν] (hν : MemLp id 2 ν) (t : Fin n → ℝ) :
    HasLaw (fun z : Fin n → ℝ => ∑ i, t i * reconstructTrait P z i)
      (gaussianReal 0 (∑ i, ∑ j, (t i * t j) *
        (variance id ν * identityByDescent P i j)).toNNReal)
      (Measure.pi fun k => gaussianReal 0 (segregationVariance P (variance id ν) k).toNNReal) := by
  let s := segregationVariance P (variance id ν)
  let T := traitTransmission P
  have hvar : (∑ k, (∑ i, t i * T i k)^2 * s k) =
      ∑ i, ∑ j, (t i * t j) * (variance id ν * identityByDescent P i j) := by
    simp_rw [← traitTransmission_covariance P ν hν]
    change _ = ∑ i, ∑ j, (t i * t j) * ∑ k, T i k * T j k * s k
    calc
      _ = ∑ k, ∑ i, ∑ j, (t i * t j) * (T i k * T j k * s k) := by
        apply Finset.sum_congr rfl
        intro k _
        simp only [pow_two, Finset.sum_mul, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ = _ := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro i _
        simp only [Finset.mul_sum]
        exact Finset.sum_comm
  have h := reconstructed_gaussian_projection P (variance id ν) (variance_nonneg id ν) t
  rw [show (∑ k, (∑ i, t i * traitTransmission P i k)^2 *
    segregationVariance P (variance id ν) k) = _ from hvar] at h
  exact h

end Rhone.Statistics
