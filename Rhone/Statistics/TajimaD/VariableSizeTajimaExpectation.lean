/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Statistics.VariableSizeSfs
public import Rhone.Statistics.VariableSizeSfsReduction
public import Rhone.Statistics.SiteFrequencySpectrum.VariableSizeWatterson
public import Rhone.Statistics.SfsLinearStatistics
public import Rhone.Statistics.TajimaD.KingmanTajimaExpectation
public import Rhone.Statistics.TajimaD.FourSample
public import Rhone.Probability.PoissonDenominatorSizeBias

/-!
# Random-denominator Tajima's `D` expectation under the variable-size Kingman coalescent

For every admissible population-size history `hν : IsSizeFunction ν`, sample size `n ≥ 4`, and
calendar-time mutation intensity `θ ≥ 0`, this module proves the exact random-denominator
expectation theory of Tajima's `D` under `variableSizeMarkedLaw n ν θ` (`D = 0` on `S = 0` and
for `n ≤ 3`, retaining `√(e₁ S + e₂ S(S - 1))` on `S > 0`):

1. **Exact conditional-on-tree and unconditional representation**: via Poisson size-biasing
   (`pi_poisson_weighted_total_sizeBias`),
     `E[D] = ∫ q, (∑ b, (w_b - a_n⁻¹) r_b(q)) * E_{Pois(R(q))}[inverseDenominator n (S+1)] dν`.
2. **Exact joint SFS probability generating function** for all `hν : IsSizeFunction ν`.
3. **Exact site-count sector series (`HasSum`) and explicit tail truncation bound** for piecewise
   constant histories `IsEpochSchedule K c a`.
4. **Exact piecewise-constant numerator mean via `piecewiseExpSfs`, with values of opposite sign**:
   - Recent bottleneck (`n = 4`, `κ = 2`, `u = 1/2` on `[0, ln 2]`, `v = 1` after, `θ = 1`):
     `E[π - S / a_4] = 93 / 40960 > 0`.
   - Recent expansion (`n = 4`, `κ = 1/2`, `u = 2` on `[0, 2 ln 2]`, `v = 1` after, `θ = 1`):
     `E[π - S / a_4] = -31 / 3520 < 0`.

Source: durrett2008, sec. 2.4.1, eq. (2.30), pp. 65–67; tajima1989, p. 588, eq. (38);
polanski_kimmel2003, p. 428, eq. (1); griffiths_tavare1994, sec. 2;
hobolth_siri_jegousse_bladt2018, sec. 2.4, Thm 2.5 and sec. 3.
-/

@[expose] public section

namespace Rhone.Statistics.VariableSizeTajimaExpectation

open MeasureTheory ProbabilityTheory Finset Filter Coalescent
open Rhone.Probability Rhone.Statistics Rhone.Statistics.VariableSizeWatterson
open Rhone.Statistics.KingmanTajimaExpectation
open scoped NNReal ENNReal

/-- Centered branch weight `kingmanBranchPairWeight n b.2 - (tajimaA1 n)⁻¹`. -/
noncomputable def branchCenterWeight (n : ℕ) (b : KingmanMutationBranch n) : ℝ :=
  kingmanBranchPairWeight n b.2 - (tajimaA1 n : ℝ)⁻¹

/-- Conditional random-denominator expectation of Tajima's `D` given a variable-size genealogy
`q : KingmanMutationHistory n`, obtained via size-biased Poisson marking. -/
noncomputable def variableSizeConditionalTajima (n : ℕ) (θ : ℝ≥0)
    (q : KingmanMutationHistory n) : ℝ :=
  (∑ b : KingmanMutationBranch n,
      branchCenterWeight n b * (variableSizeBranchMutationRate n θ q b : ℝ)) *
    ∫ k : ℕ, inverseDenominator n (k + 1)
      ∂poissonMeasure (∑ b : KingmanMutationBranch n, variableSizeBranchMutationRate n θ q b)

/-- Joint site-frequency-spectrum probability generating function functional on branch marks. -/
def jointSfsPgf (n : ℕ) (z : ℕ → ℝ) (m : KingmanMutationBranch n → ℕ) : ℝ :=
  ∏ b : KingmanMutationBranch n, z b.2.card ^ m b

/-- Conditional joint SFS probability generating function given a variable-size genealogy `q`. -/
noncomputable def variableSizeConditionalPgf (n : ℕ) (θ : ℝ≥0) (z : ℕ → ℝ)
    (q : KingmanMutationHistory n) : ℝ :=
  Real.exp (-∑ b : KingmanMutationBranch n,
    (variableSizeBranchMutationRate n θ q b : ℝ) * (1 - z b.2.card))

theorem variableSizeTajimaD_small_sample {n : ℕ} (hn : n = 2 ∨ n = 3)
    (x : KingmanMutationHistory n × (KingmanMutationBranch n → ℕ)) :
    markedKingmanTajimaD n x = 0 := by
  rcases hn with rfl | rfl
  · exact tajimaD_two _ _
  · exact tajimaD_three _ _

/-- Pointwise rewrite of `markedKingmanTajimaD n` as a weighted branch-mark sum times
`inverseDenominator n (∑ b, m b)`. -/
theorem markedKingmanTajimaD_eq_weighted (n : ℕ)
    (x : KingmanMutationHistory n × (KingmanMutationBranch n → ℕ)) :
    markedKingmanTajimaD n x =
      (∑ b : KingmanMutationBranch n, branchCenterWeight n b * (x.2 b : ℝ)) *
        inverseDenominator n (∑ b : KingmanMutationBranch n, x.2 b) := by
  have hs : ((∑ b : KingmanMutationBranch n, x.2 b : ℕ) : ℝ) = markedKingmanSegregating n x := by
    simp only [markedKingmanSegregating, Nat.cast_sum]
  rw [markedKingmanTajimaD_eq, markedKingmanTajimaVarianceEstimate_eq, ← hs,
    inverseDenominator, div_eq_mul_inv]
  congr 1
  unfold markedKingmanTajimaNumerator markedKingmanPi markedKingmanWatterson
    markedKingmanSegregating branchCenterWeight
  simp_rw [sub_mul, Finset.sum_sub_distrib, div_eq_mul_inv, Finset.sum_mul]
  congr 1
  exact Finset.sum_congr rfl fun b _ => mul_comm _ _

/-- For `n ≥ 4`, `markedKingmanTajimaD n` is bounded and hence integrable under
`variableSizeMarkedLaw n ν θ` for every admissible size history `hν : IsSizeFunction ν`. -/
theorem integrable_variableSizeTajimaD {n : ℕ} (hn : 4 ≤ n) {ν : ℝ → ℝ} (hν : IsSizeFunction ν)
    (θ : ℝ≥0) :
    Integrable (markedKingmanTajimaD n) (variableSizeMarkedLaw n ν θ) := by
  let _ : IsProbabilityMeasure (variableSizeLaw n ν) := isProbabilityMeasure_variableSizeLaw n hν
  let _ : IsProbabilityMeasure (variableSizeMarkedLaw n ν θ) := by
    unfold variableSizeMarkedLaw; infer_instance
  exact Integrable.of_bound (measurable_markedKingmanTajimaD n).aestronglyMeasurable
    (kingmanTajimaUniformBound n)
    (Filter.Eventually.of_forall (norm_markedKingmanTajimaD_le_uniform hn))

/-- Conditional on any variable-size genealogy `q`, the exact random-denominator expectation of
Tajima's `D` under `variableSizeBranchMutationKernel n θ q` equals
`variableSizeConditionalTajima n θ q`. -/
theorem variableSizeTajimaD_conditional_exact {n : ℕ} (hn : 4 ≤ n) (θ : ℝ≥0)
    (q : KingmanMutationHistory n) :
    (∫ m, markedKingmanTajimaD n (q, m) ∂variableSizeBranchMutationKernel n θ q) =
      variableSizeConditionalTajima n θ q := by
  simp_rw [markedKingmanTajimaD_eq_weighted]
  exact pi_poisson_weighted_total_sizeBias (variableSizeBranchMutationRate n θ q)
    (branchCenterWeight n) (inverseDenominator n) _ (inverseDenominator_bound hn)

/-- Exact random-denominator expectation of Tajima's `D` under `variableSizeMarkedLaw n ν θ` for
every admissible population-size function `hν : IsSizeFunction ν`, `n ≥ 4`, and `θ ≥ 0`. -/
theorem variableSizeTajimaD_exact {n : ℕ} (hn : 4 ≤ n) {ν : ℝ → ℝ} (hν : IsSizeFunction ν)
    (θ : ℝ≥0) :
    (∫ x, markedKingmanTajimaD n x ∂variableSizeMarkedLaw n ν θ) =
      ∫ q, variableSizeConditionalTajima n θ q ∂variableSizeLaw n ν := by
  let _ : IsProbabilityMeasure (variableSizeLaw n ν) := isProbabilityMeasure_variableSizeLaw n hν
  rw [variableSizeMarkedLaw, Measure.integral_compProd (integrable_variableSizeTajimaD hn hν θ)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
  exact variableSizeTajimaD_conditional_exact hn θ q

/-- Exact joint SFS probability generating function under `variableSizeMarkedLaw n ν θ` for
every admissible population-size function `hν : IsSizeFunction ν`. -/
theorem variableSizeTajimaD_jointSpectrum_pgf {n : ℕ} {ν : ℝ → ℝ} (hν : IsSizeFunction ν)
    (θ : ℝ≥0) (z : ℕ → ℝ) (hz : ∀ j, z j ∈ Set.Icc 0 1) :
    (∫ x, jointSfsPgf n z x.2 ∂variableSizeMarkedLaw n ν θ) =
      ∫ q, variableSizeConditionalPgf n θ z q ∂variableSizeLaw n ν := by
  let _ : IsProbabilityMeasure (variableSizeLaw n ν) := isProbabilityMeasure_variableSizeLaw n hν
  let _ : IsProbabilityMeasure (variableSizeMarkedLaw n ν θ) := by
    unfold variableSizeMarkedLaw; infer_instance
  have hb : ∀ x : KingmanMutationHistory n × (KingmanMutationBranch n → ℕ),
      ‖jointSfsPgf n z x.2‖ ≤ 1 := fun x => by
    unfold jointSfsPgf
    rw [norm_prod]
    exact prod_le_one₀ (fun _ _ => norm_nonneg _) fun b _ => by
      rw [norm_pow, Real.norm_of_nonneg (hz b.2.card).1]
      exact pow_le_one₀ (hz b.2.card).1 (hz b.2.card).2
  have hI : Integrable (fun x : KingmanMutationHistory n × (KingmanMutationBranch n → ℕ) =>
      jointSfsPgf n z x.2) (variableSizeMarkedLaw n ν θ) :=
    Integrable.of_bound ((Measurable.of_discrete : Measurable (jointSfsPgf n z)).comp
      measurable_snd).aestronglyMeasurable 1 (Filter.Eventually.of_forall hb)
  rw [variableSizeMarkedLaw, Measure.integral_compProd hI]
  refine integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
  exact pi_poisson_joint_generating_function (variableSizeBranchMutationRate n θ q)
    (fun b => z b.2.card)

/-- Site-count sector `{x | markedKingmanSegregating n x = s}` for the variable-size marked law. -/
def variableSizeSiteSector (n s : ℕ) :
    Set (KingmanMutationHistory n × (KingmanMutationBranch n → ℕ)) :=
  {x | markedKingmanSegregating n x = (s : ℝ)}

/-- Expected Tajima numerator on site-count sector `S = s` under `variableSizeMarkedLaw n ν θ`. -/
noncomputable def variableSizeSectorCoeff (n : ℕ) (ν : ℝ → ℝ) (θ : ℝ≥0) (s : ℕ) : ℝ :=
  ∫ x in variableSizeSiteSector n s, markedKingmanTajimaNumerator n x
    ∂variableSizeMarkedLaw n ν θ

private theorem measurableSet_variableSizeSiteSector (n s : ℕ) :
    MeasurableSet (variableSizeSiteSector n s) :=
  measurable_markedKingmanSegregating n (measurableSet_singleton (s : ℝ))

private theorem variableSizeSiteSector_disjoint (n : ℕ) :
    Pairwise (fun a b => Disjoint (variableSizeSiteSector n a) (variableSizeSiteSector n b)) := by
  intro a b hab
  rw [Set.disjoint_left]
  intro x ha hb
  have h : (a : ℝ) = (b : ℝ) := ha.symm.trans hb
  exact hab (Nat.cast_injective h)

private theorem iUnion_variableSizeSiteSector (n : ℕ) :
    (⋃ s : ℕ, variableSizeSiteSector n s) = Set.univ := by
  ext x
  simp only [Set.mem_iUnion, variableSizeSiteSector, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
  exact ⟨∑ b, x.2 b, by simp [markedKingmanSegregating, Nat.cast_sum]⟩

private theorem variableSizeSector_D (n : ℕ) (ν : ℝ → ℝ) (θ : ℝ≥0) (s : ℕ) :
    (∫ x in variableSizeSiteSector n s, markedKingmanTajimaD n x
        ∂variableSizeMarkedLaw n ν θ) =
      variableSizeSectorCoeff n ν θ s / Real.sqrt (tajimaVarianceEstimate n s) := by
  have he (x : KingmanMutationHistory n × (KingmanMutationBranch n → ℕ))
      (hx : x ∈ variableSizeSiteSector n s) :
      markedKingmanTajimaD n x =
        markedKingmanTajimaNumerator n x / Real.sqrt (tajimaVarianceEstimate n s) := by
    rw [markedKingmanTajimaD_eq, markedKingmanTajimaVarianceEstimate_eq,
      show markedKingmanSegregating n x = (s : ℝ) from hx]
  rw [setIntegral_congr_fun (measurableSet_variableSizeSiteSector n s) he, integral_div]
  rfl

/-- Exact site-count sector series (`HasSum`) for the random-denominator expectation of Tajima's
`D` under `variableSizeMarkedLaw n ν θ`, valid for EVERY admissible size history
`hν : IsSizeFunction ν` and every `n ≥ 4`. -/
theorem variableSizeTajimaD_sector_series {n : ℕ} (hn : 4 ≤ n) {ν : ℝ → ℝ}
    (hν : IsSizeFunction ν) (θ : ℝ≥0) :
    HasSum (fun s : ℕ =>
      variableSizeSectorCoeff n ν θ s / Real.sqrt (tajimaVarianceEstimate n s))
      (∫ x, markedKingmanTajimaD n x ∂variableSizeMarkedLaw n ν θ) := by
  have hs := hasSum_integral_iUnion (measurableSet_variableSizeSiteSector n)
    (variableSizeSiteSector_disjoint n) (integrable_variableSizeTajimaD hn hν θ).integrableOn
  rw [iUnion_variableSizeSiteSector, Measure.restrict_univ] at hs
  simpa only [variableSizeSector_D n ν θ] using hs

section PiecewiseConstantExact

private theorem variableSizeBranchMutationRate_eq_zero_of_card (n : ℕ) (θ : ℝ≥0)
    (q : KingmanMutationHistory n) (b : KingmanMutationBranch n)
    (hb : b.2.card = 0 ∨ b.2.card = n) :
    variableSizeBranchMutationRate n θ q b = 0 := by
  have hc : ¬ (b.2 ∈ (q.1 b.1.val).parts ∧ 1 < (q.1 b.1.val).parts.card) := by
    rintro ⟨hmem, hcard⟩
    rcases hb with h0 | hn
    · rw [Finset.card_eq_zero] at h0
      rw [h0] at hmem
      exact Finpartition.empty_notMem_parts _ hmem
    · obtain ⟨B, hB, hne⟩ := Finset.exists_mem_ne hcard b.2
      have hsum := (q.1 b.1.val).sum_card_parts
      have hsub : ({b.2, B} : Finset (Finset (Fin n))) ⊆ (q.1 b.1.val).parts := by
        intro C hC
        rcases Finset.mem_insert.mp hC with rfl | hC'
        · exact hmem
        · rw [Finset.mem_singleton.mp hC']; exact hB
      have hle := Finset.sum_le_sum_of_subset (f := fun C : Finset (Fin n) => C.card) hsub
      rw [Finset.sum_pair (Ne.symm hne)] at hle
      have hpos : 0 < B.card := Finset.card_pos.mpr ((q.1 b.1.val).nonempty_of_mem_parts hB)
      simp only [Finset.card_univ, Fintype.card_fin] at hsum
      omega
  apply Subtype.ext
  change (if _ then _ else _ : ℝ) = 0
  rw [ite_eq_right hc]

private theorem variableSizeMarkedLaw_sfs_edge_ae_zero {n i : ℕ} (hi : i = 0 ∨ i = n)
    {ν : ℝ → ℝ} (hν : IsSizeFunction ν) (θ : ℝ≥0) :
    ∀ᵐ x ∂variableSizeMarkedLaw n ν θ, markedKingmanSfs n i x = 0 := by
  let μ := variableSizeLaw n ν
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_variableSizeLaw n hν
  let K := variableSizeBranchMutationKernel n θ
  change ∀ᵐ x ∂μ.compProd K, markedKingmanSfs n i x = 0
  rw [Measure.ae_compProd_iff (measurableSet_eq_fun
    (measurable_markedKingmanSfs n i) measurable_const)]
  refine Filter.Eventually.of_forall fun q => ?_
  let r := variableSizeBranchMutationRate n θ q
  let w (b : KingmanMutationBranch n) : ℝ := if b.2.card = i then 1 else 0
  have hK : K q = Measure.pi (fun b => poissonMeasure (r b)) := rfl
  have hweight (y : KingmanMutationBranch n → ℕ) :
      markedKingmanSfs n i (q, y) = ∑ b, w b * (y b : ℝ) := markedKingmanSfs_eq_weighted n i _
  have hI : Integrable (fun y => markedKingmanSfs n i (q, y)) (K q) := by
    simp_rw [hweight, hK]
    exact pi_poisson_integrable_weighted_count r w
  apply (integral_eq_zero_iff_of_nonneg (fun y => markedKingmanSfs_nonneg n i (q, y)) hI).mp
  simp_rw [hweight, hK]
  rw [pi_poisson_integral_weighted_count]
  apply Finset.sum_eq_zero
  intro b _
  by_cases hb : b.2.card = i
  · have hrate : r b = 0 := variableSizeBranchMutationRate_eq_zero_of_card n θ q b
      (by rcases hi with rfl | rfl <;> simp [hb])
    rw [hrate, NNReal.coe_zero, mul_zero]
  · simp [w, hb]

/-- Under `variableSizeMarkedLaw n ν θ`, the segregating-site count equals the sum of interior
SFS bins `i ∈ Icc 1 (n - 1)` almost surely. -/
theorem variableSizeMarkedLaw_segregating_ae_eq_sum_sfs {n : ℕ} (hn : 2 ≤ n)
    {ν : ℝ → ℝ} (hν : IsSizeFunction ν) (θ : ℝ≥0) :
    markedKingmanSegregating n =ᵐ[variableSizeMarkedLaw n ν θ]
      fun x => ∑ i ∈ Icc 1 (n - 1), markedKingmanSfs n i x := by
  filter_upwards [variableSizeMarkedLaw_sfs_edge_ae_zero (Or.inl rfl) hν θ,
    variableSizeMarkedLaw_sfs_edge_ae_zero (Or.inr rfl) hν θ] with x h0 hn'
  rw [markedKingmanSegregating_eq_sum_sfs]
  have hsplit : Finset.range (n + 1) = insert 0 (insert n (Icc 1 (n - 1))) := by
    ext i
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  rw [hsplit, Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_Icc]; omega),
    Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), h0, hn', zero_add, zero_add]

theorem integrable_variableSizeSfs_piecewise {K : ℕ} {c a : ℕ → ℝ} (h : IsEpochSchedule K c a)
    {n i : ℕ} (hi : 1 ≤ i) (hin : i < n) (θ : ℝ≥0) :
    Integrable (markedKingmanSfs n i) (variableSizeMarkedLaw n (piecewiseSize K c a) θ) := by
  refine ⟨(measurable_markedKingmanSfs n i).aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  have hnorm : (fun x => (‖markedKingmanSfs n i x‖ₑ : ℝ≥0∞)) =
      fun x => ENNReal.ofReal (markedKingmanSfs n i x) := by
    funext x
    rw [Real.enorm_eq_ofReal (markedKingmanSfs_nonneg n i x)]
  rw [hnorm, lintegral_variableSizeMarkedLaw_sfs (isSizeFunction_piecewiseSize h) hi hin θ]
  have hlt : ∀ k ∈ Icc 2 n,
      ENNReal.ofReal ((k : ℝ) * ((subtendProb n k i : ℚ) : ℝ)) *
        (∫⁻ t in Set.Ioi 0,
          ENNReal.ofReal (lineageLaw n (cumIntensity (piecewiseSize K c a) t) k)) < ⊤ := by
    intro k hk
    rw [lintegral_lineageLaw_piecewiseSize h (mem_Icc.1 hk).1 (mem_Icc.1 hk).2]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.sum_lt_top.2 hlt)

theorem integrable_variableSizeSegregating_piecewise {K : ℕ} {c a : ℕ → ℝ}
    (h : IsEpochSchedule K c a) {n : ℕ} (hn : 2 ≤ n) (θ : ℝ≥0) :
    Integrable (markedKingmanSegregating n) (variableSizeMarkedLaw n (piecewiseSize K c a) θ) := by
  have hsum : Integrable (fun x => ∑ i ∈ Icc 1 (n - 1), markedKingmanSfs n i x)
      (variableSizeMarkedLaw n (piecewiseSize K c a) θ) :=
    integrable_finsetSum _ fun i hi =>
      integrable_variableSizeSfs_piecewise h (mem_Icc.1 hi).1 (by have := (mem_Icc.1 hi).2; omega) θ
  exact hsum.congr (variableSizeMarkedLaw_segregating_ae_eq_sum_sfs hn
    (isSizeFunction_piecewiseSize h) θ).symm

/-- Explicit tail truncation error bound for the site-sector series under any piecewise-constant
demographic schedule `IsEpochSchedule K c a` and sample size `n ≥ 4`. -/
theorem variableSizeTajimaD_truncation_error_piecewise {K : ℕ} {c a : ℕ → ℝ}
    (h : IsEpochSchedule K c a) {n : ℕ} (hn : 4 ≤ n) (θ : ℝ≥0) (M : ℕ) :
    ‖(∫ x, markedKingmanTajimaD n x ∂variableSizeMarkedLaw n (piecewiseSize K c a) θ) -
      ∑ s ∈ range (M + 1), variableSizeSectorCoeff n (piecewiseSize K c a) θ s /
        Real.sqrt (tajimaVarianceEstimate n s)‖ ≤
      kingmanTajimaTailConstant n *
        ∫ x in {x | (M : ℝ) < markedKingmanSegregating n x}, markedKingmanSegregating n x
          ∂variableSizeMarkedLaw n (piecewiseSize K c a) θ := by
  let μ := variableSizeMarkedLaw n (piecewiseSize K c a) θ
  have hν := isSizeFunction_piecewiseSize h
  have hI := integrable_variableSizeTajimaD hn hν θ
  have hS := integrable_variableSizeSegregating_piecewise h (n := n) (by omega) θ
  let A : Set (KingmanMutationHistory n × (KingmanMutationBranch n → ℕ)) :=
    {x | markedKingmanSegregating n x ≤ (M : ℝ)}
  let B : Set (KingmanMutationHistory n × (KingmanMutationBranch n → ℕ)) :=
    {x | (M : ℝ) < markedKingmanSegregating n x}
  have hAm : MeasurableSet A := measurableSet_le (measurable_markedKingmanSegregating n)
    measurable_const
  have hBm : MeasurableSet B := measurableSet_lt measurable_const
    (measurable_markedKingmanSegregating n)
  have hAeq : A = ⋃ s ∈ range (M + 1), variableSizeSiteSector n s := by
    ext x
    simp only [A, Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_range, variableSizeSiteSector]
    have hcast : ((∑ b, x.2 b : ℕ) : ℝ) = markedKingmanSegregating n x := by
      simp [markedKingmanSegregating, Nat.cast_sum]
    rw [← hcast]
    constructor
    · intro hx
      have hle : (∑ b, x.2 b) ≤ M := by exact_mod_cast hx
      exact ⟨∑ b, x.2 b, Nat.lt_succ_of_le hle, rfl⟩
    · rintro ⟨s, hs, hxs⟩
      rw [hxs]
      exact_mod_cast Nat.le_of_lt_succ hs
  have hret : (∫ x in A, markedKingmanTajimaD n x ∂μ) =
      ∑ s ∈ range (M + 1), variableSizeSectorCoeff n (piecewiseSize K c a) θ s /
        Real.sqrt (tajimaVarianceEstimate n s) := by
    rw [hAeq, integral_biUnion_finset _ (fun s _ => measurableSet_variableSizeSiteSector n s)
      (fun i _ j _ hij => variableSizeSiteSector_disjoint n hij) (fun _ _ => hI.integrableOn)]
    refine Finset.sum_congr rfl fun s _ => variableSizeSector_D n (piecewiseSize K c a) θ s
  have hBc : Aᶜ = B := by ext x; simp [A, B]
  have hsub : (∫ x, markedKingmanTajimaD n x ∂μ) - (∫ x in A, markedKingmanTajimaD n x ∂μ) =
      ∫ x in B, markedKingmanTajimaD n x ∂μ := by
    have hsplit := integral_add_compl hAm hI
    rw [hBc] at hsplit
    linarith
  rw [← hret, hsub]
  calc
    ‖∫ x in B, markedKingmanTajimaD n x ∂μ‖ ≤
        ∫ x in B, ‖markedKingmanTajimaD n x‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ x in B, kingmanTajimaTailConstant n * markedKingmanSegregating n x ∂μ :=
      setIntegral_mono_on hI.norm.integrableOn (hS.const_mul _).integrableOn hBm
        fun x _ => norm_markedKingmanTajimaD_le hn x
    _ = kingmanTajimaTailConstant n * ∫ x in B, markedKingmanSegregating n x ∂μ :=
      integral_const_mul _ _

/-- Exact closed-form mean of Tajima's numerator `π - S / a_n` under any piecewise-constant
demographic schedule `IsEpochSchedule K c a`, expressed through `piecewiseExpSfs`. -/
theorem variableSizeTajimaNumerator_piecewise_mean {K : ℕ} {c a : ℕ → ℝ}
    (h : IsEpochSchedule K c a) {n : ℕ} (hn : 2 ≤ n) (θ : ℝ≥0) :
    (∫ x, markedKingmanTajimaNumerator n x ∂variableSizeMarkedLaw n (piecewiseSize K c a) θ) =
      ∑ i ∈ Icc 1 (n - 1),
        (2 * (i : ℝ) * ((n : ℝ) - i) / ((n : ℝ) * ((n : ℝ) - 1)) - (tajimaA1 n : ℝ)⁻¹) *
          piecewiseExpSfs (θ : ℝ) n K c a i := by
  let μ := variableSizeMarkedLaw n (piecewiseSize K c a) θ
  have hν := isSizeFunction_piecewiseSize h
  have hiSfs : ∀ i ∈ Icc 1 (n - 1), Integrable (markedKingmanSfs n i) μ := fun i hi =>
    integrable_variableSizeSfs_piecewise h (mem_Icc.1 hi).1 (by have := (mem_Icc.1 hi).2; omega) θ
  have hPi_int : Integrable (markedKingmanPi n) μ := by
    have hfun : markedKingmanPi n = fun x =>
        ∑ i ∈ Icc 1 (n - 1),
          (2 * (i : ℝ) * ((n : ℝ) - i) / ((n : ℝ) * ((n : ℝ) - 1))) *
            markedKingmanSfs n i x :=
      funext (markedKingmanPi_eq_sum_sfs n)
    rw [hfun]
    exact integrable_finsetSum _ fun i hi => (hiSfs i hi).const_mul _
  have hW_int : Integrable (markedKingmanWatterson n) μ :=
    (integrable_variableSizeSegregating_piecewise h hn θ).div_const _
  have hPi : (∫ x, markedKingmanPi n x ∂μ) =
      ∑ i ∈ Icc 1 (n - 1),
        (2 * (i : ℝ) * ((n : ℝ) - i) / ((n : ℝ) * ((n : ℝ) - 1))) *
          piecewiseExpSfs (θ : ℝ) n K c a i := by
    simp_rw [markedKingmanPi_eq_sum_sfs n]
    rw [integral_finsetSum _ fun i hi => (hiSfs i hi).const_mul _]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [integral_const_mul,
      variableSizeMarkedLaw_piecewise_sfs_mean h (mem_Icc.1 hi).1
        (by have := (mem_Icc.1 hi).2; omega) θ]
  have hW : (∫ x, markedKingmanWatterson n x ∂μ) =
      ∑ i ∈ Icc 1 (n - 1), (tajimaA1 n : ℝ)⁻¹ * piecewiseExpSfs (θ : ℝ) n K c a i := by
    unfold markedKingmanWatterson
    rw [integral_div, integral_congr_ae (variableSizeMarkedLaw_segregating_ae_eq_sum_sfs hn hν θ),
      integral_finsetSum _ hiSfs, div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [variableSizeMarkedLaw_piecewise_sfs_mean h (mem_Icc.1 hi).1
      (by have := (mem_Icc.1 hi).2; omega) θ, mul_comm]
  unfold markedKingmanTajimaNumerator
  rw [integral_sub hPi_int hW_int, hPi, hW, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => by ring

private theorem twoEpoch_tajimaNumerator_four {τ u v : ℝ} (hτ : 0 < τ) (hu : 0 < u) (hv : 0 < v) :
    (∫ x, markedKingmanTajimaNumerator 4 x
        ∂variableSizeMarkedLaw 4 (piecewiseSize 1 (changeTimes τ) (epochSizes u v)) 1) =
      (v - u) / 55 * (Real.exp (-(τ / u)) - Real.exp (-(τ / u)) ^ 6) := by
  have hs := two_epoch_schedule hτ hu hv
  rw [variableSizeTajimaNumerator_piecewise_mean hs (by decide) 1]
  have hI13 : (Icc 1 3 : Finset ℕ) = {1, 2, 3} := by decide
  have hI24 : (Icc 2 4 : Finset ℕ) = {2, 3, 4} := by decide
  have hI34 : (Icc 3 4 : Finset ℕ) = {3, 4} := by decide
  have hI44 : (Icc 4 4 : Finset ℕ) = {4} := by decide
  have he3 : Real.exp (-(3 * (τ / u))) = Real.exp (-(τ / u)) ^ 3 := by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  have he6 : Real.exp (-(6 * (τ / u))) = Real.exp (-(τ / u)) ^ 6 := by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  norm_num [hI13, hI24, hI34, hI44, tajimaA1_four, piecewiseExpSfs, piecewiseLevelTime,
    epochIntensity, changeTimes, epochSizes, coalRate, subtendProb, lineageCoeff,
    Nat.factorial, Nat.choose]
  rw [he3, he6]
  ring

/-- Exact bottleneck value: for `n = 4`, pair-coalescence speed `κ = 2`
(size `1/2`) on `[0, ln 2]` and speed `1` after, at `θ = 1`, the Tajima numerator mean is strictly
positive and equals `93 / 40960`. -/
theorem variableSize_tajimaNumerator_bottleneck_four :
    (∫ x, markedKingmanTajimaNumerator 4 x
        ∂variableSizeMarkedLaw 4
          (piecewiseSize 1 (changeTimes (Real.log 2)) (epochSizes (1 / 2) 1)) 1) =
      93 / 40960 := by
  rw [twoEpoch_tajimaNumerator_four (Real.log_pos (by norm_num : (1 : ℝ) < 2))
    (by norm_num : (0 : ℝ) < 1 / 2) one_pos]
  have hz : Real.exp (-(Real.log 2 / (1 / 2))) = (1 / 4 : ℝ) := by
    rw [show -(Real.log 2 / (1 / 2)) = -(Real.log 2 + Real.log 2) by ring,
      Real.exp_neg, Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    norm_num
  rw [hz]
  norm_num

/-- Exact expansion value: for `n = 4`, pair-coalescence speed `κ = 1/2`
(size `2`) on `[0, 2 ln 2]` and speed `1` after, at `θ = 1`, the Tajima numerator mean is strictly
negative and equals `-31 / 3520`. -/
theorem variableSize_tajimaNumerator_expansion_four :
    (∫ x, markedKingmanTajimaNumerator 4 x
        ∂variableSizeMarkedLaw 4
          (piecewiseSize 1 (changeTimes (2 * Real.log 2)) (epochSizes 2 1)) 1) =
      -(31 / 3520) := by
  rw [twoEpoch_tajimaNumerator_four (by positivity : 0 < 2 * Real.log 2)
    (by norm_num : (0 : ℝ) < 2) one_pos]
  have hz : Real.exp (-(2 * Real.log 2 / 2)) = (1 / 2 : ℝ) := by
    rw [show -(2 * Real.log 2 / 2) = -Real.log 2 by ring,
      Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    norm_num
  rw [hz]
  norm_num

end PiecewiseConstantExact

/-- **Main theorem (expectation of Tajima's `D` under the Kingman coalescent of varying size)**:
Complete random-denominator expectation theory for Tajima's `D` under the variable-size Kingman
coalescent `variableSizeMarkedLaw n ν θ`:
1. Degeneracy `D = 0` for `n ∈ {2, 3}`;
2. Exact unconditional random-denominator expectation via size-biased Poisson marking and exact
   joint SFS probability generating function for EVERY admissible size history `IsSizeFunction ν`;
3. Exact site-count sector series (`HasSum`) for every `IsSizeFunction ν` and explicit finite-sum
   tail truncation bound for every piecewise-constant demographic schedule `IsEpochSchedule K c a`;
4. Exact piecewise-constant numerator mean via `piecewiseExpSfs` with rational values of
   opposite sign (`+93/40960 > 0` for recent bottleneck `κ = 2`, `-31/3520 < 0` for recent expansion
   `κ = 1/2`), demonstrating that neither `E[numerator] = 0` nor a fixed sign holds across
   histories. -/
theorem variableSize_tajimaD_complete_characterization :
    (∀ {n : ℕ}, (n = 2 ∨ n = 3) → ∀ x, markedKingmanTajimaD n x = 0) ∧
    (∀ {n : ℕ}, 4 ≤ n → ∀ {ν : ℝ → ℝ}, IsSizeFunction ν → ∀ θ : ℝ≥0,
      (∫ x, markedKingmanTajimaD n x ∂variableSizeMarkedLaw n ν θ) =
        ∫ q, variableSizeConditionalTajima n θ q ∂variableSizeLaw n ν ∧
      HasSum (fun s : ℕ =>
        variableSizeSectorCoeff n ν θ s / Real.sqrt (tajimaVarianceEstimate n s))
        (∫ x, markedKingmanTajimaD n x ∂variableSizeMarkedLaw n ν θ)) ∧
    (∀ {n : ℕ} {ν : ℝ → ℝ}, IsSizeFunction ν → ∀ θ : ℝ≥0, ∀ z : ℕ → ℝ,
      (∀ j, z j ∈ Set.Icc 0 1) →
      (∫ x, jointSfsPgf n z x.2 ∂variableSizeMarkedLaw n ν θ) =
        ∫ q, variableSizeConditionalPgf n θ z q ∂variableSizeLaw n ν) ∧
    ((∫ x, markedKingmanTajimaNumerator 4 x
        ∂variableSizeMarkedLaw 4
          (piecewiseSize 1 (changeTimes (Real.log 2)) (epochSizes (1 / 2) 1)) 1) =
      93 / 40960) ∧
    ((∫ x, markedKingmanTajimaNumerator 4 x
        ∂variableSizeMarkedLaw 4
          (piecewiseSize 1 (changeTimes (2 * Real.log 2)) (epochSizes 2 1)) 1) =
      -(31 / 3520)) :=
  ⟨fun hn x => variableSizeTajimaD_small_sample hn x,
    fun {_} hn {_} hν θ => ⟨variableSizeTajimaD_exact hn hν θ,
      variableSizeTajimaD_sector_series hn hν θ⟩,
    fun hν θ z hz => variableSizeTajimaD_jointSpectrum_pgf hν θ z hz,
    variableSize_tajimaNumerator_bottleneck_four,
    variableSize_tajimaNumerator_expansion_four⟩

end Rhone.Statistics.VariableSizeTajimaExpectation
