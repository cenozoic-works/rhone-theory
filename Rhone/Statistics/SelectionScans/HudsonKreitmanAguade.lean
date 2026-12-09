/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Statistics.TreeLengthLaplace
public import Rhone.Statistics.SegregatingMoments
public import Rhone.Probability.FinitePoissonCounts
public import Mathlib.Probability.Moments.Covariance

/-! # Hudson kreitman aguade -/

@[expose] public section
noncomputable section
namespace Rhone.Statistics.HudsonKreitmanAguade
open MeasureTheory ProbabilityTheory Rhone.Probability Rhone.Coalescent
open scoped NNReal

def pairRate (d a : ℝ≥0) (e : ℝ) : ℝ≥0 :=
  d + a * ⟨max 0 e, le_max_left _ _⟩

def pairKernel (d a : ℝ≥0) : Kernel ℝ ℕ where
  toFun e := poissonMeasure (pairRate d a e)
  measurable' := measurable_poissonMeasure.comp (by
    have h : Measurable (fun e : ℝ => (⟨max 0 e, le_max_left _ _⟩ : ℝ≥0)) :=
      (show Measurable (fun e : ℝ => max 0 e) by fun_prop).subtype_mk
    exact measurable_const.add (measurable_const.mul h))

instance pairKernel_markov (d a : ℝ≥0) : IsMarkovKernel (pairKernel d a) where
  isProbabilityMeasure _ := by change IsProbabilityMeasure (poissonMeasure _); infer_instance

def pairLaw (d a : ℝ≥0) : Measure (ℝ × ℕ) :=
  (expMeasure 1).compProd (pairKernel d a)

def divergence (z : ℝ × ℕ) : ℝ := z.2

private theorem unit_exp_max_moments :
    (∫ e, max (0 : ℝ) e ∂expMeasure 1) = 1 ∧
    (∫ e, (max (0 : ℝ) e)^2 ∂expMeasure 1) = 2 := by
  constructor
  · simpa using integral_pow_mul_exp_expMeasure_one (a := 0) (by norm_num) 1
  · simpa using integral_pow_mul_exp_expMeasure_one (a := 0) (by norm_num) 2

private theorem pair_integral_first_second (d a : ℝ≥0) :
    Integrable divergence (pairLaw d a) ∧
    Integrable (fun z => divergence z ^ 2) (pairLaw d a) ∧
    (∫ z, divergence z ∂pairLaw d a) = (d : ℝ) + a ∧
    (∫ z, divergence z ^ 2 ∂pairLaw d a) =
      ((d : ℝ) + a)^2 + (a : ℝ)^2 + ((d : ℝ)+a) := by
  let E := expMeasure 1
  let : IsProbabilityMeasure E := isProbabilityMeasure_expMeasure one_pos
  let x (e : ℝ) := max (0 : ℝ) e
  let r (e : ℝ) := (d : ℝ) + (a : ℝ) * x e
  have hxm : (∫ e, x e ∂E) = 1 := unit_exp_max_moments.1
  have hxs : (∫ e, x e ^ 2 ∂E) = 2 := unit_exp_max_moments.2
  have hix : Integrable x E := .of_integral_ne_zero (hxm ▸ one_ne_zero)
  have hixs : Integrable (fun e => x e ^ 2) E := .of_integral_ne_zero (hxs ▸ two_ne_zero)
  have hir : Integrable r E := (integrable_const _).add (hix.const_mul _)
  have hSquare (e : ℝ) : r e ^ 2 =
      (d : ℝ)^2 + (2*(d : ℝ)*(a : ℝ))*x e + (a : ℝ)^2*x e^2 := by
    unfold r
    ring
  have hir2 : Integrable (fun e => r e^2) E := by
    simp_rw [hSquare]
    exact ((integrable_const _).add (hix.const_mul _)).add (hixs.const_mul _)
  have hd (e : ℝ) : (∫ k, (k : ℝ) ∂pairKernel d a e) = r e :=
    poisson_integral_count (pairRate d a e)
  have hd2 (e : ℝ) : (∫ k, (k : ℝ)^2 ∂pairKernel d a e) = r e ^ 2 + r e :=
    poisson_integral_count_sq (pairRate d a e)
  have hm : Measurable divergence := by unfold divergence; fun_prop
  have hiD : Integrable divergence (pairLaw d a) := by
    apply (Measure.integrable_compProd_iff hm.aestronglyMeasurable).mpr
    constructor
    · exact ae_of_all _ fun e => poisson_integrable_count (pairRate d a e)
    · have hAbs (k : ℕ) : |(k : ℝ)| = k := abs_of_nonneg (Nat.cast_nonneg k)
      simp_rw [divergence, Real.norm_eq_abs, hAbs, hd]
      exact hir
  have hiD2 : Integrable (fun z => divergence z ^ 2) (pairLaw d a) := by
    apply (Measure.integrable_compProd_iff (hm.pow_const 2).aestronglyMeasurable).mpr
    constructor
    · exact ae_of_all _ fun e => poisson_integrable_count_sq (pairRate d a e)
    · have hAbs (k : ℕ) : |(k : ℝ)^2| = (k : ℝ)^2 := abs_of_nonneg (sq_nonneg _)
      simp_rw [divergence, Real.norm_eq_abs, hAbs, hd2]
      exact hir2.add hir
  have hmr : (∫ e, r e ∂E) = (d : ℝ) + a := by
    unfold r
    rw [integral_add (integrable_const _) (hix.const_mul _), integral_const,
      integral_const_mul, hxm, mul_one, probReal_univ, one_smul]
  have hmr2 : (∫ e, r e ^ 2 ∂E) = ((d : ℝ)+a)^2+(a : ℝ)^2 := by
    simp_rw [hSquare]
    let C (_ : ℝ) := (d : ℝ)^2
    let L (e : ℝ) := (2*(d : ℝ)*(a : ℝ))*x e
    let Q (e : ℝ) := (a : ℝ)^2*x e^2
    have hC : Integrable C E := integrable_const _
    have hL : Integrable L E := hix.const_mul _
    have hQ : Integrable Q E := hixs.const_mul _
    have hsum : (∫ e, C e+L e+Q e ∂E) =
        (∫ e, C e ∂E) + (∫ e, L e ∂E) + (∫ e, Q e ∂E) := by
      calc
        _ = (∫ e, C e+L e ∂E) + (∫ e, Q e ∂E) := by
          simpa only [Pi.add_apply] using (integral_add (hC.add hL) hQ)
        _ = _ := by rw [integral_add hC hL]
    rw [hsum]
    unfold C L Q
    rw [integral_const, integral_const_mul, integral_const_mul, hxm, hxs,
      probReal_univ, one_smul]
    ring
  refine ⟨hiD, hiD2, ?_, ?_⟩
  · rw [pairLaw, Measure.integral_compProd hiD]
    simp_rw [divergence, hd]
    exact hmr
  · rw [pairLaw, Measure.integral_compProd hiD2]
    simp_rw [divergence, hd2]
    rw [integral_add hir2 hir, hmr2, hmr]

theorem pair_mean_variance (d a : ℝ≥0) :
    (∫ z, divergence z ∂pairLaw d a) = (d : ℝ) + a ∧
    variance divergence (pairLaw d a) = (d : ℝ) + a + (a : ℝ)^2 := by
  obtain ⟨_, hInt2, hMean, hSecond⟩ := pair_integral_first_second d a
  have hmeas : Measurable divergence := by unfold divergence; fun_prop
  have hLp : MemLp divergence 2 (pairLaw d a) :=
    (memLp_two_iff_integrable_sq hmeas.aestronglyMeasurable).mpr hInt2
  let : IsProbabilityMeasure (pairLaw d a) :=
    haveI : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
    inferInstanceAs (IsProbabilityMeasure ((expMeasure 1).compProd (pairKernel d a)))
  refine ⟨hMean, ?_⟩
  rw [variance_eq_sub hLp]
  change (∫ z, divergence z ^ 2 ∂pairLaw d a) - (∫ z, divergence z ∂pairLaw d a)^2 = _
  rw [hMean, hSecond]
  ring

theorem all_pairs_mean {Ω I : Type*} [MeasurableSpace Ω] [Fintype I] [Nonempty I]
    (ν : Measure Ω) (D : I → Ω → ℝ) (m : ℝ)
    (hD : ∀ j, Integrable (D j) ν) (hMean : ∀ j, (∫ z, D j z ∂ν) = m) :
    (∫ z, (∑ j, D j z) / (Fintype.card I : ℝ) ∂ν) = m := by
  have hcard : (Fintype.card I : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [integral_div, integral_finsetSum _ (fun i _ => hD i)]
  simp only [hMean, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ hcard

theorem polymorphism_divergence_cross_locus (n : ℕ) (hn : 2 ≤ n)
    (θ₁ θ₂ T η : ℝ≥0) :
    (∫ z, markedKingmanSegregating n z ∂markedKingmanLaw n θ₁) *
      (∫ z, divergence z ∂pairLaw (θ₂*T) (θ₂*η)) =
    (∫ z, markedKingmanSegregating n z ∂markedKingmanLaw n θ₂) *
      (∫ z, divergence z ∂pairLaw (θ₁*T) (θ₁*η)) := by
  rw [markedKingmanSegregating_mean hn, markedKingmanSegregating_mean hn,
    (pair_mean_variance (θ₂*T) (θ₂*η)).1, (pair_mean_variance (θ₁*T) (θ₁*η)).1]
  push_cast
  ring

theorem shared_marks_covariance {I : Type*} [Fintype I]
    (rate : I → ℝ≥0) (u v : I → ℝ) :
    covariance (fun z : I → ℕ => ∑ i, u i * (z i : ℝ))
      (fun z : I → ℕ => ∑ i, v i * (z i : ℝ))
      (Measure.pi (fun i => poissonMeasure (rate i))) =
      ∑ i, u i * v i * (rate i : ℝ) := by
  classical
  let ν := Measure.pi (fun i => poissonMeasure (rate i))
  let X (i : I) (z : I → ℕ) : ℝ := z i
  have hLp (i : I) : MemLp (X i) 2 ν :=
    (memLp_two_iff_integrable_sq (pi_poisson_integrable_count rate i).aestronglyMeasurable).mpr
      (by
        simpa only [X, ← pow_two] using pi_poisson_integrable_count_product rate i i)
  have hCov (i j : I) :
      covariance (X i) (X j) ν = if i = j then (rate i : ℝ) else 0 := by
    rw [covariance_eq_sub (hLp i) (hLp j)]
    change (∫ z : I → ℕ, (z i : ℝ) * (z j : ℝ) ∂ν) -
        (∫ z : I → ℕ, (z i : ℝ) ∂ν) * (∫ z : I → ℕ, (z j : ℝ) ∂ν) = _
    unfold ν
    rw [pi_poisson_integral_count_product_general, pi_poisson_integral_count, pi_poisson_integral_count]
    by_cases hij : i = j
    · subst j; simp; ring
    · simp [hij]
  change covariance (fun z => ∑ i, u i * X i z) (fun z => ∑ i, v i * X i z) ν = _
  rw [covariance_fun_sum_fun_sum (fun i => (hLp i).const_mul _) (fun i => (hLp i).const_mul _)]
  simp only [covariance_const_mul_left, covariance_const_mul_right, hCov, mul_ite, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  apply Finset.sum_congr rfl
  intro i _
  ring

end Rhone.Statistics.HudsonKreitmanAguade
