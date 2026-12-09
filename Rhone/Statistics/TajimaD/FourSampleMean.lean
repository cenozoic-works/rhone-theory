/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Statistics.TajimaD.FourSampleLaw
public import Rhone.Statistics.Identifiability.PositiveGammaTransforms
public import Rhone.Probability.PoissonDenominatorSizeBias

/-! # Unconditional mean of Tajima's D in the four-tip Kingman model -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace Rhone.Probability
open Finset

private theorem pi_poisson_integral_count_mul_pow_sum {ι : Type*} [Fintype ι] (r : ι → ℝ≥0)
    (a : ι) {z : ℝ} (hz : z ∈ Set.Icc 0 1) :
    (∫ c : ι → ℕ, (c a : ℝ) * z ^ (∑ j, c j) ∂Measure.pi (fun j => poissonMeasure (r j))) =
      (r a : ℝ) * z * Real.exp (-((∑ j, (r j : ℝ)) * (1-z))) := by
  classical
  have h (k : ℕ) : ‖z ^ k‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (pow_nonneg hz.1 k)]
    exact pow_le_one₀ hz.1 hz.2
  rw [pi_poisson_count_total_sizeBias r a (fun k => z^k) 1 h]
  simp_rw [pow_succ]
  rw [integral_mul_const, poisson_integral_pow, NNReal.coe_sum]
  ring

end Rhone.Probability

namespace Rhone.Statistics

open Finset Coalescent MarkovChain Rhone.Probability
noncomputable section

private abbrev Marked4 := KingmanMutationHistory 4 × (KingmanMutationBranch 4 → ℕ)
private noncomputable abbrev tree4 := (partitionChain (Fin 4)).jumpHoldLaw ⊥
private noncomputable abbrev L4 := kingmanFiniteReward 4 (fun π => (π.parts.card : ℝ))
private noncomputable abbrev R4 := kingmanFiniteReward 4 (kingmanDiversityReward 4)
private noncomputable abbrev num4 := markedKingmanTajimaNumerator 4

set_option maxHeartbeats 1000000 in
private theorem tilt_formula (θ : ℝ≥0) {z : ℝ} (hz : z ∈ Set.Icc 0 1) :
    (∫ x : Marked4, num4 x * z ^ (∑ b, x.2 b) ∂markedKingmanLaw 4 θ) =
      ∫ h, Real.exp (-((θ : ℝ) / 2 * (1-z) * L4 h)) *
        (z * ((θ : ℝ) / 2 * (R4 h - (6/11) * L4 h))) ∂tree4 := by
  have hb (x : Marked4) : ‖z ^ (∑ b, x.2 b)‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (pow_nonneg hz.1 _)]
    exact pow_le_one₀ hz.1 hz.2
  have hM : Measurable (fun x : Marked4 => z ^ (∑ b, x.2 b)) := by
    apply (Measurable.of_discrete (f := fun k : ℕ => z^k)).comp
    fun_prop
  have hI : Integrable (fun x : Marked4 => num4 x * z ^ (∑ b, x.2 b))
      (markedKingmanLaw 4 θ) :=
    (integrable_markedKingmanTajimaNumerator (by decide) θ).mul_bdd hM.aestronglyMeasurable
      (ae_of_all _ hb)
  rw [show markedKingmanLaw 4 θ = tree4.compProd (kingmanBranchMutationKernel 4 θ) from rfl,
    Measure.integral_compProd hI]
  apply integral_congr_ae
  refine ae_of_all _ fun h => ?_
  let r := kingmanBranchMutationRate 4 θ h
  let w (b : KingmanMutationBranch 4) : ℝ := kingmanBranchPairWeight 4 b.2 - 6/11
  have hW (m : KingmanMutationBranch 4 → ℕ) : num4 (h, m) = ∑ b, w b * (m b : ℝ) := by
    unfold num4 markedKingmanTajimaNumerator markedKingmanPi markedKingmanWatterson markedKingmanSegregating
    rw [tajimaA1_four]
    simp_rw [w, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
    push_cast
    ring
  simp_rw [hW, Finset.sum_mul, mul_assoc]
  change (∫ m, ∑ b, w b * ((m b : ℝ) * z ^ (∑ a, m a))
      ∂Measure.pi (fun j => poissonMeasure (r j))) = _
  have hi (b : KingmanMutationBranch 4) :
      Integrable (fun m : KingmanMutationBranch 4 → ℕ => (m b : ℝ) * z ^ (∑ a, m a))
        (Measure.pi (fun j => poissonMeasure (r j))) :=
    (pi_poisson_integrable_count r b).mul_bdd Measurable.of_discrete.aestronglyMeasurable
      (ae_of_all _ fun m => hb (h,m))
  rw [integral_finsetSum _ (fun b _ => (hi b).const_mul (w b))]
  simp_rw [integral_const_mul, pi_poisson_integral_count_mul_pow_sum r _ hz]
  simp_rw [← mul_assoc, ← Finset.sum_mul]
  have hL : (∑ j, (r j : ℝ)) = (θ : ℝ) / 2 * L4 h :=
    sum_kingmanBranchMutationRate 4 θ h
  have hR : (∑ j, w j * (r j : ℝ)) = (θ : ℝ) / 2 * (R4 h - (6/11) * L4 h) := by
    simp_rw [w, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
    change _ - (6/11) * (∑ j, (r j : ℝ)) = _
    rw [hL, sum_kingmanBranchMutationRate_weight (by decide) θ h]
    ring
  rw [hL, hR]
  ring_nf

private theorem one_site_numerator_formula (θ : ℝ≥0) :
    (∫ x in kingmanOneSite 4, num4 x ∂markedKingmanLaw 4 θ) =
      ∫ h, Real.exp (-((θ : ℝ) / 2 * L4 h)) *
        ((θ : ℝ) / 2 * (R4 h - (6/11) * L4 h)) ∂tree4 := by
  let e (h : KingmanMutationHistory 4) := Real.exp (-((θ : ℝ) / 2 * L4 h))
  have he : Measurable e := by
    exact ((measurable_kingmanFiniteReward 4 _).const_mul _).neg.exp
  have heb (h : KingmanMutationHistory 4) : ‖e h‖ ≤ 1 := by
    unfold e
    rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_one_iff]
    exact neg_nonpos.mpr (mul_nonneg (by positivity)
      (kingmanFiniteReward_nonneg 4 _ (fun π => Nat.cast_nonneg π.parts.card) h))
  have hiPi : Integrable (fun h => ((θ : ℝ) / 2 * R4 h) * e h) tree4 :=
    ((integrable_kingmanFiniteDiversityReward (by decide : 2 ≤ 4)).const_mul _).mul_bdd
      he.aestronglyMeasurable (ae_of_all _ heb)
  have hiL : Integrable (fun h => ((θ : ℝ) / 2 * L4 h) * e h) tree4 :=
    ((integrable_kingmanFiniteLength 4).const_mul _).mul_bdd
      he.aestronglyMeasurable (ae_of_all _ heb)
  have heq : ∀ x ∈ kingmanOneSite 4, num4 x = markedKingmanPi 4 x - 6/11 := by
    intro x hx
    have hs : markedKingmanSegregating 4 x = 1 := by
      unfold markedKingmanSegregating
      exact_mod_cast (show ∑ b, x.2 b = 1 from hx)
    unfold num4 markedKingmanTajimaNumerator markedKingmanWatterson
    rw [hs, tajimaA1_four]
    norm_num
  rw [setIntegral_congr_fun (measurableSet_kingmanOneSite 4) heq,
    integral_sub (integrable_markedKingmanPi (by decide) θ).integrableOn (integrable_const _),
    setIntegral_const, smul_eq_mul]
  change (∫ x in {x : Marked4 | ∑ b, x.2 b = 1}, markedKingmanPi 4 x ∂markedKingmanLaw 4 θ)
    - (markedKingmanLaw 4 θ).real {x | ∑ b, x.2 b = 1} * (6/11) = _
  rw [markedKingman_one_site_integral_pi (by decide), markedKingmanLaw_real_sum_eq]
  simp only [pow_one, Nat.factorial_one, Nat.cast_one, div_one]
  have hh : (fun h : KingmanMutationHistory 4 => e h * ((θ : ℝ) / 2 * (R4 h - (6/11) * L4 h))) =
      (fun h => ((θ : ℝ) / 2 * R4 h) * e h - (6/11) * (((θ : ℝ) / 2 * L4 h) * e h)) := by
    funext h
    ring
  change (∫ h, e h * ((θ : ℝ) / 2 * R4 h) ∂tree4) -
    (∫ h, e h * ((θ : ℝ) / 2 * L4 h) ∂tree4) * (6/11) = ∫ h,
      e h * ((θ : ℝ) / 2 * (R4 h - (6/11) * L4 h)) ∂tree4
  rw [hh, integral_sub hiPi (hiL.const_mul _), integral_const_mul]
  simp_rw [mul_comm (e _)]
  ring

private theorem one_site_numerator_integral_neg (θ : ℝ≥0) (hθ : 0 < θ) :
    (∫ x in kingmanOneSite 4, num4 x ∂markedKingmanLaw 4 θ) < 0 := by
  have h := markedKingman_four_one_site_tajimaD_mean_neg θ hθ
  have hd : ∀ x ∈ kingmanOneSite 4, markedKingmanTajimaD 4 x =
      num4 x / Real.sqrt (2/363) := by
    intro x hx
    have hs : markedKingmanSegregating 4 x = 1 := by
      unfold markedKingmanSegregating
      exact_mod_cast (show ∑ b, x.2 b = 1 from hx)
    rw [markedKingmanTajimaD_eq, markedKingmanTajimaVarianceEstimate_eq, hs,
      tajimaVarianceEstimate, tajimaE1_four, tajimaE2_four]
    norm_num
  rw [setIntegral_congr_fun (measurableSet_kingmanOneSite 4) hd, integral_div] at h
  have hN := (div_lt_iff₀ (markedKingman_four_one_site_mass_pos θ hθ)).mp h
  rw [zero_mul] at hN
  have hs : 0 < Real.sqrt (2 / 363) := by positivity
  simpa only [zero_mul] using (div_lt_iff₀ hs).mp hN

/-- Tilting the four-tip marked numerator by its segregating count gives the one-site
numerator at mutation rate θ(1−z). This identity concerns the actual marked tree law. -/
theorem markedKingman_four_tilted_numerator_one_site (θ : ℝ≥0) {z : ℝ} (hz : z ∈ Set.Ioo 0 1) :
    (∫ x : KingmanMutationHistory 4 × (KingmanMutationBranch 4 → ℕ),
      markedKingmanTajimaNumerator 4 x * z ^ (∑ b, x.2 b) ∂markedKingmanLaw 4 θ) =
      (z / (1 - z)) * ∫ x in kingmanOneSite 4, markedKingmanTajimaNumerator 4 x
        ∂markedKingmanLaw 4 ⟨(θ : ℝ) * (1-z), mul_nonneg θ.2 (sub_nonneg.mpr hz.2.le)⟩ := by
  let θ' : ℝ≥0 := ⟨(θ : ℝ) * (1-z), mul_nonneg θ.2 (sub_nonneg.mpr hz.2.le)⟩
  change _ = (z/(1-z)) * (∫ x in kingmanOneSite 4, num4 x ∂markedKingmanLaw 4 θ')
  rw [tilt_formula θ ⟨hz.1.le, hz.2.le⟩, one_site_numerator_formula θ', ← integral_const_mul]
  apply integral_congr_ae
  refine ae_of_all _ fun h => ?_
  have hc : ((θ' : ℝ) / 2 * L4 h) = (θ : ℝ) / 2 * (1-z) * L4 h := by
    change (θ : ℝ) * (1-z) / 2 * L4 h = _
    ring
  dsimp only
  rw [hc]
  change _ = z / (1-z) * (Real.exp _ *
    (((θ : ℝ) * (1-z)) / 2 * (R4 h - 6/11 * L4 h)))
  field_simp [(sub_pos.mpr hz.2).ne']

/-- Exact marked Kingman centered-numerator generating function at four tips and θ = 1. -/
theorem markedKingman_four_unit_numerator_generating_function {z : ℝ} (hz : z ∈ Set.Ioo 0 1) :
    (∫ x : KingmanMutationHistory 4 × (KingmanMutationBranch 4 → ℕ),
      markedKingmanTajimaNumerator 4 x * z ^ (∑ b, x.2 b) ∂markedKingmanLaw 4 1) =
      6 / ((2 - z) * (3 - z) * (4 - z)) * z *
        (1 / (99 * (2 - z)) + 1 / (99 * (3 - z)) - 1 / (22 * (4 - z))) := by
  let t : ℝ≥0 := ⟨1 - z, sub_nonneg.mpr hz.2.le⟩
  rw [markedKingman_four_tilted_numerator_one_site 1 hz]
  have ht : (⟨((1 : ℝ≥0) : ℝ) * (1 - z), mul_nonneg (1 : ℝ≥0).2
      (sub_nonneg.mpr hz.2.le)⟩ : ℝ≥0) = t := by ext; simp [t]
  rw [ht]
  have hd : ∀ x ∈ kingmanOneSite 4, num4 x = markedKingmanPi 4 x - 6 / 11 := by
    intro x hx
    have hs : markedKingmanSegregating 4 x = 1 := by
      unfold markedKingmanSegregating
      exact_mod_cast (show ∑ b, x.2 b = 1 from hx)
    unfold num4 markedKingmanTajimaNumerator markedKingmanWatterson
    rw [hs, tajimaA1_four]
    norm_num
  rw [setIntegral_congr_fun (measurableSet_kingmanOneSite 4) hd,
    integral_sub (integrable_markedKingmanPi (by decide) t).integrableOn (integrable_const _),
    setIntegral_const, smul_eq_mul, markedKingman_four_one_site_pi_integral,
    markedKingman_four_one_site_mass]
  change z / (1-z) * (6 / (((1-z)+1)*((1-z)+2)*((1-z)+3)) *
    (5/9 * ((1-z)/((1-z)+1) + (1-z)/((1-z)+2)) + 1/2 * (1-z)/((1-z)+3)) -
    (6 / (((1-z)+1)*((1-z)+2)*((1-z)+3)) *
    ((1-z)/((1-z)+1) + (1-z)/((1-z)+2) + (1-z)/((1-z)+3))) * (6/11)) = _
  rw [show (1-z)+1 = 2-z by ring, show (1-z)+2 = 3-z by ring, show (1-z)+3 = 4-z by ring]
  have h1 : 1-z ≠ 0 := by linarith [hz.2]
  have h2 : 2-z ≠ 0 := by linarith [hz.2]
  have h3 : 3-z ≠ 0 := by linarith [hz.2]
  have h4 : 4-z ≠ 0 := by linarith [hz.2]
  field_simp [h1, h2, h3, h4]
  ring

private theorem markedKingman_four_tilted_numerator_neg (θ : ℝ≥0) (hθ : 0 < θ)
    {z : ℝ} (hz : z ∈ Set.Ioo 0 1) :
    (∫ x : Marked4, num4 x * z ^ (∑ b, x.2 b) ∂markedKingmanLaw 4 θ) < 0 := by
  let θ' : ℝ≥0 := ⟨(θ : ℝ) * (1-z), mul_nonneg θ.2 (sub_nonneg.mpr hz.2.le)⟩
  have hθr : 0 < (θ : ℝ) := NNReal.coe_pos.mpr hθ
  have ht : 0 < 1-z := sub_pos.mpr hz.2
  have hθ' : 0 < θ' := NNReal.coe_pos.mp (mul_pos hθr ht)
  rw [markedKingman_four_tilted_numerator_one_site θ hz]
  exact mul_neg_of_pos_of_neg (div_pos hz.1 ht) (one_site_numerator_integral_neg θ' hθ')

open Rhone.Statistics.Identifiability.ErlangApproximation

private abbrev Time := Rhone.Algebra.Identifiability.ErlangApproximation.PositiveTime
private noncomputable def scaleMeasure : Measure (Time × Time) :=
  (positiveGamma (1/2) 1).prod (positiveGamma (1/2) (170/83))

private instance : IsProbabilityMeasure (positiveGamma (1/2) 1) :=
  positiveGamma_probability (by norm_num) (by norm_num)

private instance : IsProbabilityMeasure (positiveGamma (1/2) (170/83)) :=
  positiveGamma_probability (by norm_num) (by norm_num)

private instance : IsProbabilityMeasure scaleMeasure := by
  unfold scaleMeasure
  infer_instance

private noncomputable def decay (u : Time × Time) : ℝ :=
  Real.exp (-((u.1 : ℝ) + (u.2 : ℝ)))

private theorem decay_mem (u : Time × Time) : decay u ∈ Set.Ioo 0 1 := by
  refine ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr ?_⟩
  exact neg_neg_of_pos (add_pos u.1.property u.2.property)

private theorem measurable_decay : Measurable decay := by
  unfold decay
  fun_prop

private theorem integral_decay_pow (j : ℕ) :
    (∫ u, decay u ^ j ∂scaleMeasure) =
      Real.sqrt (1 / (1 + (j : ℝ))) * Real.sqrt ((170/83) / (170/83 + (j : ℝ))) := by
  unfold scaleMeasure
  have hf (u : Time × Time) : decay u ^ j =
      Real.exp (-(j : ℝ) * (u.1 : ℝ)) * Real.exp (-(j : ℝ) * (u.2 : ℝ)) := by
    unfold decay
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    ring
  simp_rw [hf]
  rw [integral_prod_mul (fun t : Time => Real.exp (-(j : ℝ) * t))
      (fun t : Time => Real.exp (-(j : ℝ) * t)),
    positiveGamma_laplace (by norm_num) (by norm_num) (Nat.cast_nonneg j),
    positiveGamma_laplace (by norm_num) (by norm_num) (Nat.cast_nonneg j)]
  simp only [Real.sqrt_eq_rpow]

private def count4 (x : Marked4) : ℕ := ∑ b, x.2 b

private theorem measurable_count4 : Measurable count4 := by unfold count4; fun_prop

private theorem count4_cast (x : Marked4) : (count4 x : ℝ) = markedKingmanSegregating 4 x := by
  unfold count4 markedKingmanSegregating
  push_cast
  rfl

private theorem num4_eq_zero_of_count4_eq_zero (x : Marked4) (hx : count4 x = 0) :
    num4 x = 0 := by
  have hcount := (sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp
    (show ∑ b, x.2 b = 0 from hx)
  have hm (b : KingmanMutationBranch 4) : x.2 b = 0 := hcount b (mem_univ b)
  unfold num4 markedKingmanTajimaNumerator markedKingmanWatterson markedKingmanPi
  rw [← count4_cast, hx]
  simp [hm]

private theorem gamma_scalar (m : ℝ) (hm : 0 ≤ m) :
    (Real.sqrt (1/(1+m)) * Real.sqrt ((170/83)/(170/83+m))) / Real.sqrt (2/363) =
      1 / Real.sqrt ((2/363 : ℝ)*(m+1) + (83/30855)*(m+1)*((m+1)-1)) := by
  have hx : 0 < (1 : ℝ) + m := by positivity
  have hy : 0 < (170/83 : ℝ) + m := by positivity
  have hv : 0 < (2/363 : ℝ) * (m+1) + (83/30855) * (m+1) * ((m+1)-1) := by
    rw [add_sub_cancel_right]
    positivity
  have he : (1 / (1+m) * ((170/83)/(170/83+m))) / (2/363) =
      1 / ((2/363 : ℝ)*(m+1) + (83/30855)*(m+1)*((m+1)-1)) := by
    apply (eq_div_iff hv.ne').2
    field_simp [hx.ne', hy.ne']
    ring
  rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_div (by positivity), he,
    Real.sqrt_div (by positivity), Real.sqrt_one]

private theorem tajimaD_four_gamma_mixture (x : Marked4) :
    markedKingmanTajimaD 4 x =
      (1 / Real.sqrt (2/363)) * (∫ u, num4 x * decay u ^ (count4 x - 1) ∂scaleMeasure) := by
  rcases h : count4 x with _ | j
  · have hs := count4_cast x
    rw [h] at hs
    rw [markedKingmanTajimaD, ← hs, Nat.cast_zero, tajimaD_zero_segregating,
      num4_eq_zero_of_count4_eq_zero x h]
    simp
  · have hcast : markedKingmanSegregating 4 x = (j : ℝ) + 1 := by
      rw [← count4_cast, h, Nat.cast_succ]
    rw [Nat.succ_sub_one, integral_const_mul, integral_decay_pow,
      markedKingmanTajimaD_eq, markedKingmanTajimaVarianceEstimate_eq,
      tajimaVarianceEstimate, tajimaE1_four, tajimaE2_four, hcast]
    push_cast
    let m : ℝ := j
    let v := (2/363 : ℝ)*(m+1) + (83/30855)*(m+1)*((m+1)-1)
    let b := Real.sqrt (1/(1+m)) * Real.sqrt ((170/83)/(170/83+m))
    have hk : b / Real.sqrt (2/363) = 1 / Real.sqrt v :=
      gamma_scalar m (Nat.cast_nonneg j)
    change num4 x / Real.sqrt v = (1 / Real.sqrt (2/363)) * (num4 x * b)
    calc
      _ = num4 x * (1 / Real.sqrt v) := by ring
      _ = _ := by rw [← hk]; ring

theorem markedKingman_four_tajimaD_integral_neg (θ : ℝ≥0) (hθ : 0 < θ) :
    (∫ x : KingmanMutationHistory 4 × (KingmanMutationBranch 4 → ℕ),
      markedKingmanTajimaD 4 x ∂markedKingmanLaw 4 θ) < 0 := by
  let μ := markedKingmanLaw 4 θ
  let F (p : Marked4 × (Time × Time)) :=
    num4 p.1 * decay p.2 ^ (count4 p.1 - 1)
  have hF : Measurable F := by
    unfold F
    have hM : Measurable num4 := measurable_markedKingmanTajimaNumerator 4
    have hC : Measurable count4 := measurable_count4
    have hD : Measurable decay := measurable_decay
    fun_prop
  have hI : Integrable F (μ.prod scaleMeasure) := by
    refine ((integrable_markedKingmanTajimaNumerator (by decide) θ).norm.mul_prod
      (integrable_const (1 : ℝ))).mono' hF.aestronglyMeasurable ?_
    refine ae_of_all _ fun p => ?_
    have hd := decay_mem p.2
    have hp := pow_le_one₀ (n := count4 p.1 - 1) hd.1.le hd.2.le
    unfold F
    rw [norm_mul, Real.norm_of_nonneg (pow_nonneg hd.1.le _), mul_one]
    exact mul_le_of_le_one_right (norm_nonneg (num4 p.1)) hp
  have hT : ∀ u, (∫ x, F (x,u) ∂μ) < 0 := by
    intro u
    have hz := decay_mem u
    have ht := markedKingman_four_tilted_numerator_neg θ hθ hz
    have hc (x : Marked4) : num4 x * decay u ^ (∑ b, x.2 b) = decay u * F (x,u) := by
      change num4 x * decay u ^ count4 x = _
      rcases h : count4 x with _ | k
      · simp [F, h, num4_eq_zero_of_count4_eq_zero x h]
      · simp [F, h, pow_succ]
        ring
    simp_rw [hc] at ht
    rw [integral_const_mul] at ht
    exact neg_of_mul_neg_right ht hz.1.le
  have hmain : (∫ x, markedKingmanTajimaD 4 x ∂μ) =
      (1 / Real.sqrt (2/363)) * (∫ u, ∫ x, F (x,u) ∂μ ∂scaleMeasure) := by
    simp_rw [tajimaD_four_gamma_mixture]
    rw [integral_const_mul]
    congr 1
    exact integral_integral_swap hI
  rw [hmain]
  apply mul_neg_of_pos_of_neg (by positivity)
  have hP : Integrable (fun u => -(∫ x, F (x,u) ∂μ)) scaleMeasure :=
    hI.integral_prod_right.neg
  have hpos (u : Time × Time) : 0 < -(∫ x, F (x,u) ∂μ) := neg_pos.mpr (hT u)
  have hsupport : Function.support (fun u => -(∫ x, F (x,u) ∂μ)) = Set.univ := by
    ext u
    simp [(hT u).ne]
  have hp := (integral_pos_iff_support_of_nonneg (fun u => (hpos u).le) hP).mpr
    (by rw [hsupport, measure_univ]; exact zero_lt_one)
  rw [integral_neg] at hp
  exact neg_pos.mp hp

end
end Rhone.Statistics
