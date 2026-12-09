/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Rhone.Statistics.Identifiability.PoissonRandomField.VariableSizePrfOverdispersion
public import Mathlib.Probability.Moments.Covariance

/-! # Covariance of variable-size marked Kingman spectra -/

@[expose] public section
namespace Rhone.Statistics

open Coalescent Finset MeasureTheory ProbabilityTheory Rhone.Probability
open Identifiability
open scoped NNReal

/-- Source: fu1995, eq. (1). -/
def kingmanMutationBranchesInBin (n i : ℕ) : Finset (KingmanMutationBranch n) :=
  univ.filter (fun b => b.2.card = i)

/-- Source: fu1995, eq. (1)–(3); griffiths_tavare1994, sec. 2. -/
noncomputable def variableSizeBinExposure (n i : ℕ) (θ : ℝ≥0) (q : VariableSizePath n) : ℝ :=
  ∑ b ∈ kingmanMutationBranchesInBin n i, (variableSizeBranchMutationRate n θ q b : ℝ)

private theorem markedKingmanSfs_eq_sum_bin (n i : ℕ) (q : VariableSizePath n)
    (y : KingmanMutationBranch n → ℕ) :
    markedKingmanSfs n i (q, y) = ∑ b ∈ kingmanMutationBranchesInBin n i, (y b : ℝ) := by
  rw [markedKingmanSfs_eq_weighted, kingmanMutationBranchesInBin, sum_filter]
  apply sum_congr rfl
  intro b _
  split_ifs <;> simp

private theorem variableSizeBinExposure_eq_weighted (n i : ℕ) (θ : ℝ≥0) (q : VariableSizePath n) :
    variableSizeBinExposure n i θ q =
      ∑ b : KingmanMutationBranch n,
        (if b.2.card = i then (1 : ℝ) else 0) * variableSizeBranchMutationRate n θ q b := by
  rw [variableSizeBinExposure, kingmanMutationBranchesInBin, sum_filter]
  apply sum_congr rfl
  intro b _
  split_ifs <;> simp

private theorem measurable_variableSizeBinExposure (n i : ℕ) (θ : ℝ≥0) :
    Measurable (variableSizeBinExposure n i θ) :=
  Finset.measurable_sum _ fun b _ =>
    measurable_subtype_coe.comp (measurable_variableSizeBranchMutationRate n θ b)

private theorem variableSizeBinExposure_nonneg (n i : ℕ) (θ : ℝ≥0) (q : VariableSizePath n) :
    0 ≤ variableSizeBinExposure n i θ q :=
  sum_nonneg fun b _ => NNReal.coe_nonneg (variableSizeBranchMutationRate n θ q b)

private theorem variableSizeBinExposure_le_total (n i : ℕ) (θ : ℝ≥0) (q : VariableSizePath n) :
    variableSizeBinExposure n i θ q ≤ variableSizeMutationExposure n θ q :=
  sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => NNReal.coe_nonneg _)

private theorem memLp_two_variableSizeBinExposure {ν : ℝ → ℝ} (n i : ℕ) (θ : ℝ≥0)
    (h₂ : Integrable (fun q => variableSizeMutationExposure n θ q ^ 2) (variableSizeLaw n ν)) :
    MemLp (variableSizeBinExposure n i θ) 2 (variableSizeLaw n ν) := by
  apply (memLp_two_iff_integrable_sq
    (measurable_variableSizeBinExposure n i θ).aestronglyMeasurable).mpr
  apply h₂.mono' ((measurable_variableSizeBinExposure n i θ).pow_const 2).aestronglyMeasurable
  exact Filter.Eventually.of_forall fun q => by
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (variableSizeBinExposure_nonneg n i θ q)
      (variableSizeBinExposure_le_total n i θ q) 2

private theorem integral_variableSizeBranchMutationKernel_bin (n i : ℕ) (θ : ℝ≥0)
    (q : VariableSizePath n) :
    ∫ y, markedKingmanSfs n i (q, y) ∂variableSizeBranchMutationKernel n θ q =
      variableSizeBinExposure n i θ q := by
  simp_rw [markedKingmanSfs_eq_weighted, variableSizeBinExposure_eq_weighted]
  exact pi_poisson_integral_weighted_count (variableSizeBranchMutationRate n θ q)
    (fun b => if b.2.card = i then (1 : ℝ) else 0)

private theorem integral_variableSizeBranchMutationKernel_bin_sq (n i : ℕ) (θ : ℝ≥0)
    (q : VariableSizePath n) :
    ∫ y, markedKingmanSfs n i (q, y) ^ 2 ∂variableSizeBranchMutationKernel n θ q =
      variableSizeBinExposure n i θ q ^ 2 + variableSizeBinExposure n i θ q := by
  have hs : ∑ b : KingmanMutationBranch n,
      (if b.2.card = i then (1 : ℝ) else 0) ^ 2 * variableSizeBranchMutationRate n θ q b =
      variableSizeBinExposure n i θ q := by
    rw [variableSizeBinExposure_eq_weighted]
    apply sum_congr rfl
    intro b _
    split_ifs <;> simp
  simp_rw [markedKingmanSfs_eq_weighted]
  rw [show variableSizeBranchMutationKernel n θ q =
    Measure.pi (fun b => poissonMeasure (variableSizeBranchMutationRate n θ q b)) from rfl,
    pi_poisson_integral_weighted_count_sq, hs, variableSizeBinExposure_eq_weighted]

private theorem memLp_two_variableSizeMarkedSfs {ν : ℝ → ℝ} (hν : IsSizeFunction ν)
    (n i : ℕ) (θ : ℝ≥0)
    (h₂ : Integrable (fun q => variableSizeMutationExposure n θ q ^ 2) (variableSizeLaw n ν)) :
    MemLp (markedKingmanSfs n i) 2 (variableSizeMarkedLaw n ν θ) := by
  let μ := variableSizeLaw n ν
  let : IsProbabilityMeasure μ := isProbabilityMeasure_variableSizeLaw n hν
  let K := variableSizeBranchMutationKernel n θ
  let L := variableSizeBinExposure n i θ
  let f := markedKingmanSfs n i
  have hLp : MemLp L 2 μ := memLp_two_variableSizeBinExposure n i θ h₂
  have hL₂ : Integrable (fun q => L q ^ 2) μ :=
    (memLp_two_iff_integrable_sq
      (measurable_variableSizeBinExposure n i θ).aestronglyMeasurable).mp hLp
  have hm : Measurable f := measurable_markedKingmanSfs n i
  change MemLp f 2 (μ.compProd K)
  apply (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr
  apply (Measure.integrable_compProd_iff (hm.pow_const 2).aestronglyMeasurable).mpr
  constructor
  · apply Filter.Eventually.of_forall
    intro q
    simp_rw [f, markedKingmanSfs_eq_weighted]
    exact pi_poisson_integrable_weighted_count_sq (variableSizeBranchMutationRate n θ q)
      (fun b => if b.2.card = i then (1 : ℝ) else 0)
  · simp_rw [Real.norm_of_nonneg (sq_nonneg (f _))]
    have hs (q : VariableSizePath n) : ∫ y, f (q, y) ^ 2 ∂K q = L q ^ 2 + L q :=
      integral_variableSizeBranchMutationKernel_bin_sq n i θ q
    simp_rw [hs]
    exact hL₂.add (hLp.integrable (by norm_num))

private theorem integral_variableSizeMarkedSfs_eq_exposure {ν : ℝ → ℝ} (hν : IsSizeFunction ν)
    (n i : ℕ) (θ : ℝ≥0)
    (h₂ : Integrable (fun q => variableSizeMutationExposure n θ q ^ 2) (variableSizeLaw n ν)) :
    (∫ x, markedKingmanSfs n i x ∂variableSizeMarkedLaw n ν θ) =
      ∫ q, variableSizeBinExposure n i θ q ∂variableSizeLaw n ν := by
  let μ := variableSizeLaw n ν
  let : IsProbabilityMeasure μ := isProbabilityMeasure_variableSizeLaw n hν
  let K := variableSizeBranchMutationKernel n θ
  have hLp : MemLp (markedKingmanSfs n i) 2 (μ.compProd K) :=
    memLp_two_variableSizeMarkedSfs hν n i θ h₂
  have h : Integrable (markedKingmanSfs n i) (μ.compProd K) := hLp.integrable (by norm_num)
  change (∫ x, markedKingmanSfs n i x ∂μ.compProd K) = _
  rw [Measure.integral_compProd h]
  exact integral_congr_ae (Filter.Eventually.of_forall
    (integral_variableSizeBranchMutationKernel_bin n i θ))

private theorem integral_variableSizeBranchMutationKernel_bin_mul (n : ℕ) {i j : ℕ}
    (hij : i ≠ j) (θ : ℝ≥0) (q : VariableSizePath n) :
    ∫ y, markedKingmanSfs n i (q, y) * markedKingmanSfs n j (q, y)
      ∂variableSizeBranchMutationKernel n θ q =
      variableSizeBinExposure n i θ q * variableSizeBinExposure n j θ q := by
  let r := variableSizeBranchMutationRate n θ q
  let K := Measure.pi (fun b => poissonMeasure (r b))
  simp_rw [markedKingmanSfs_eq_sum_bin, sum_mul, mul_sum]
  change (∫ y : KingmanMutationBranch n → ℕ,
    ∑ b ∈ kingmanMutationBranchesInBin n i,
      ∑ c ∈ kingmanMutationBranchesInBin n j, (y b : ℝ) * (y c : ℝ) ∂K) = _
  rw [integral_finsetSum _ (fun b _ => integrable_finsetSum _ (fun c _ =>
    pi_poisson_integrable_count_product r b c))]
  simp_rw [integral_finsetSum _ (fun c _ => pi_poisson_integrable_count_product r _ c)]
  unfold variableSizeBinExposure
  simp_rw [sum_mul, mul_sum]
  apply sum_congr rfl
  intro b hb
  apply sum_congr rfl
  intro c hc
  have hbc : b ≠ c := by
    intro he
    subst c
    exact hij ((mem_filter.mp hb).2.symm.trans (mem_filter.mp hc).2)
  change (∫ y : KingmanMutationBranch n → ℕ, (y b : ℝ) * (y c : ℝ) ∂K) = (r b : ℝ) * r c
  rw [pi_poisson_integral_count_product_general]
  simp [hbc]

/-- Source: fu1995, eq. (1)–(3); griffiths_tavare1994, sec. 2. -/
theorem variableSizeMarkedSfs_covariance {ν : ℝ → ℝ} (hν : IsSizeFunction ν)
    (n i j : ℕ) (θ : ℝ≥0)
    (h₂ : Integrable (fun q => variableSizeMutationExposure n θ q ^ 2) (variableSizeLaw n ν)) :
    cov[markedKingmanSfs n i, markedKingmanSfs n j; variableSizeMarkedLaw n ν θ] =
      cov[variableSizeBinExposure n i θ, variableSizeBinExposure n j θ; variableSizeLaw n ν] +
        if i = j then (∫ q, variableSizeBinExposure n i θ q ∂variableSizeLaw n ν) else 0 := by
  let μ := variableSizeLaw n ν
  let : IsProbabilityMeasure μ := isProbabilityMeasure_variableSizeLaw n hν
  let K := variableSizeBranchMutationKernel n θ
  let : IsProbabilityMeasure (variableSizeMarkedLaw n ν θ) := by
    change IsProbabilityMeasure (μ.compProd K)
    infer_instance
  have hLp (k : ℕ) : MemLp (variableSizeBinExposure n k θ) 2 μ :=
    memLp_two_variableSizeBinExposure n k θ h₂
  have hf (k : ℕ) : MemLp (markedKingmanSfs n k) 2 (variableSizeMarkedLaw n ν θ) :=
    memLp_two_variableSizeMarkedSfs hν n k θ h₂
  have hm (k : ℕ) := integral_variableSizeMarkedSfs_eq_exposure hν n k θ h₂
  rw [covariance_eq_sub (hf i) (hf j), covariance_eq_sub (hLp i) (hLp j), hm i, hm j]
  by_cases hij : i = j
  · subst j
    simp only [ite_true, ← pow_two, Pi.pow_apply]
    have hsq (q : VariableSizePath n) :
        ∫ y, markedKingmanSfs n i (q, y) ^ 2 ∂K q =
          variableSizeBinExposure n i θ q ^ 2 + variableSizeBinExposure n i θ q :=
      integral_variableSizeBranchMutationKernel_bin_sq n i θ q
    have hI : Integrable (fun x => markedKingmanSfs n i x ^ 2) (μ.compProd K) :=
      (memLp_two_iff_integrable_sq
        (measurable_markedKingmanSfs n i).aestronglyMeasurable).mp (hf i)
    have hL₂ : Integrable (fun q => variableSizeBinExposure n i θ q ^ 2) μ :=
      (memLp_two_iff_integrable_sq
        (measurable_variableSizeBinExposure n i θ).aestronglyMeasurable).mp (hLp i)
    change (∫ x, markedKingmanSfs n i x ^ 2 ∂μ.compProd K) - _ = _
    rw [Measure.integral_compProd hI]
    simp_rw [hsq]
    rw [integral_add hL₂ ((hLp i).integrable (by norm_num))]
    change (∫ q, variableSizeBinExposure n i θ q ^ 2 ∂μ) +
      (∫ q, variableSizeBinExposure n i θ q ∂μ) - (∫ q, variableSizeBinExposure n i θ q ∂μ) ^ 2 =
      (∫ q, variableSizeBinExposure n i θ q ^ 2 ∂μ) -
        (∫ q, variableSizeBinExposure n i θ q ∂μ) ^ 2 + ∫ q, variableSizeBinExposure n i θ q ∂μ
    ring
  · simp only [hij, ite_false, add_zero]
    have hI : Integrable (fun x => markedKingmanSfs n i x * markedKingmanSfs n j x)
        (μ.compProd K) :=
      (hf i).integrable_mul (hf j)
    change (∫ x, markedKingmanSfs n i x * markedKingmanSfs n j x ∂μ.compProd K) - _ = _
    rw [Measure.integral_compProd hI]
    have he := integral_congr_ae (μ := μ) (Filter.Eventually.of_forall
      (integral_variableSizeBranchMutationKernel_bin_mul n hij θ))
    rw [show (∫ q, ∫ y, markedKingmanSfs n i (q, y) * markedKingmanSfs n j (q, y) ∂K q ∂μ) =
      (∫ q, variableSizeBinExposure n i θ q * variableSizeBinExposure n j θ q ∂μ) from he]
    rfl

/-- Source: fu1995, eq. (1)–(3); griffiths_tavare1994, sec. 2. -/
theorem variableSizeMarkedSfs_covariance_offDiagonal {ν : ℝ → ℝ} (hν : IsSizeFunction ν)
    (n : ℕ) {i j : ℕ} (hij : i ≠ j) (θ : ℝ≥0)
    (h₂ : Integrable (fun q => variableSizeMutationExposure n θ q ^ 2) (variableSizeLaw n ν)) :
    cov[markedKingmanSfs n i, markedKingmanSfs n j; variableSizeMarkedLaw n ν θ] =
      cov[variableSizeBinExposure n i θ, variableSizeBinExposure n j θ; variableSizeLaw n ν] := by
  simpa only [hij, ite_false, add_zero] using variableSizeMarkedSfs_covariance hν n i j θ h₂

/-- Source: fu1995, eq. (1)–(3); griffiths_tavare1994, sec. 2. -/
theorem variableSizeMarkedSfs_covariance_piecewise {n K : ℕ} (hn : 2 ≤ n)
    {c a : ℕ → ℝ} (h : IsEpochSchedule K c a) (i j : ℕ) (θ : ℝ≥0) :
    cov[markedKingmanSfs n i, markedKingmanSfs n j;
        variableSizeMarkedLaw n (piecewiseSize K c a) θ] =
      cov[variableSizeBinExposure n i θ, variableSizeBinExposure n j θ;
        variableSizeLaw n (piecewiseSize K c a)] +
      if i = j then
        (∫ q, variableSizeBinExposure n i θ q ∂variableSizeLaw n (piecewiseSize K c a)) else 0 :=
  variableSizeMarkedSfs_covariance (isSizeFunction_piecewiseSize h) n i j θ
    (integrable_variableSizeMutationExposure_sq_piecewise hn h θ)

end Rhone.Statistics
