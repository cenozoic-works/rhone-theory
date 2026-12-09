/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Statistics.InfinitesimalModel
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Infinitesimal model with selection and multi-generation propagation

Source: barton_etheridge_veber2017, Thm 1, secs. 2–5. -/

@[expose] public section

namespace Rhone.Statistics.InfinitesimalSelectionBEV

open MeasureTheory ProbabilityTheory Rhone.Statistics.InfinitesimalModel Filter Topology
open scoped ENNReal NNReal

section QuenchedMultivariateCLT

/-- Source: barton_etheridge_veber2017, sec. 2. -/
abbrev MultiMeiosisSpace (N' M : ℕ) : Type := Fin N' → MeiosisSpace M

/-- Source: barton_etheridge_veber2017, sec. 2. -/
noncomputable def multiMeiosisLaw (N' M : ℕ) : Measure (MultiMeiosisSpace N' M) :=
  (PMF.uniformOfFintype (MultiMeiosisSpace N' M)).toMeasure

instance multiMeiosisLaw_isProbabilityMeasure (N' M : ℕ) :
    IsProbabilityMeasure (multiMeiosisLaw N' M) := by
  unfold multiMeiosisLaw
  infer_instance

/-- Source: barton_etheridge_veber2017, sec. 2. -/
def multiOffspringTrait {N' M : ℕ} (α : Fin M → ℝ)
    (P₁ P₂ : Fin N' → DiploidGenotype M) (ω : MultiMeiosisSpace N' M) : Fin N' → ℝ :=
  fun u => traitValue α (offspringGenotype (P₁ u) (P₂ u) (ω u))

/-- Source: barton_etheridge_veber2017, sec. 2. -/
noncomputable def multiSegResidual {N' M : ℕ} (α : Fin M → ℝ)
    (P₁ P₂ : Fin N' → DiploidGenotype M) (ω : MultiMeiosisSpace N' M) : Fin N' → ℝ :=
  fun u => segregationResidualDip α (P₁ u) (P₂ u) (ω u)

/-- Source: barton_etheridge_veber2017, sec. 2. -/
noncomputable def midparentTrait {N' M : ℕ} (α : Fin M → ℝ)
    (P₁ P₂ : Fin N' → DiploidGenotype M) : Fin N' → ℝ :=
  fun u => (traitValue α (P₁ u) + traitValue α (P₂ u)) / 2

/-- Source: barton_etheridge_veber2017, sec. 2. -/
noncomputable def multiGaussian {N' : ℕ} (m v : Fin N' → ℝ) : Measure (Fin N' → ℝ) :=
  Measure.pi (fun u => gaussianReal (m u) (v u).toNNReal)

instance multiGaussian_isProbabilityMeasure {N' : ℕ} (m v : Fin N' → ℝ) :
    IsProbabilityMeasure (multiGaussian m v) := by
  unfold multiGaussian
  infer_instance

/-- Source: barton_etheridge_veber2017, sec. 2. -/
noncomputable def jointSegCharFun {N' M : ℕ} (α : Fin M → ℝ)
    (P₁ P₂ : Fin N' → DiploidGenotype M) (t : Fin N' → ℝ) : ℂ :=
  ∫ ω, Complex.exp (Complex.I * ((∑ u, t u * multiSegResidual α P₁ P₂ ω u : ℝ) : ℂ))
    ∂(multiMeiosisLaw N' M)

/-- Source: barton_etheridge_veber2017, sec. 2. -/
noncomputable def multiGaussCharFun {N' : ℕ} (v t : Fin N' → ℝ) : ℂ :=
  Complex.exp ((-(∑ u, t u ^ 2 * v u / 2) : ℝ) : ℂ)

private theorem card_meiosisSpace_eq (M : ℕ) :
    Fintype.card (MeiosisSpace M) = 2 ^ (2 * M) := by
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  rw [← pow_add, two_mul]

private theorem multiMeiosisLaw_eq_pi (N' M : ℕ) :
    multiMeiosisLaw N' M = Measure.pi (fun _ : Fin N' => meiosisLaw M) := by
  classical
  refine (Measure.pi_eq fun s _ => ?_).symm
  unfold multiMeiosisLaw meiosisLaw
  rw [PMF.toMeasure_apply_fintype]
  have hcard_fn :
      Fintype.card (Fin N' → MeiosisSpace M) = (Fintype.card (MeiosisSpace M)) ^ N' := by
    simp
  have hL : (∑ x : Fin N' → MeiosisSpace M,
      (Set.univ.pi s).indicator (PMF.uniformOfFintype (Fin N' → MeiosisSpace M)) x) =
      ((Finset.univ.filter (fun x : Fin N' → MeiosisSpace M => ∀ i, x i ∈ s i)).card : ℝ≥0∞) *
        ((Fintype.card (MeiosisSpace M) : ℝ≥0∞)⁻¹) ^ N' := by
    have hind : ∀ x : Fin N' → MeiosisSpace M,
        (Set.univ.pi s).indicator (PMF.uniformOfFintype (Fin N' → MeiosisSpace M)) x =
          (Set.univ.pi s).indicator
            (fun _ => (((Fintype.card (MeiosisSpace M)) ^ N' : ℕ) : ℝ≥0∞)⁻¹) x := fun x => by
      simp only [Set.indicator]
      split_ifs <;> simp [PMF.uniformOfFintype_apply, hcard_fn]
    simp_rw [hind]
    rw [Finset.sum_indicator_eq_sum_filter, Finset.sum_const, nsmul_eq_mul]
    congr 1
    · congr 2; ext x; simp
    · push_cast; rw [ENNReal.inv_pow]
  have hR : (∏ i : Fin N', (PMF.uniformOfFintype (MeiosisSpace M)).toMeasure (s i)) =
      (∏ i : Fin N', ((Finset.univ.filter (· ∈ s i)).card : ℝ≥0∞)) *
        ((Fintype.card (MeiosisSpace M) : ℝ≥0∞)⁻¹) ^ N' := by
    have h1 : ∀ i : Fin N', (PMF.uniformOfFintype (MeiosisSpace M)).toMeasure (s i) =
        ((Finset.univ.filter (· ∈ s i)).card : ℝ≥0∞) *
          (Fintype.card (MeiosisSpace M) : ℝ≥0∞)⁻¹ := fun i => by
      rw [PMF.toMeasure_apply_fintype, Finset.sum_indicator_eq_sum_filter]
      simp [PMF.uniformOfFintype_apply, Finset.sum_const, nsmul_eq_mul]
    simp_rw [h1, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [hL, hR]
  congr 1
  norm_cast
  have hcard : Finset.univ.filter (fun x : Fin N' → MeiosisSpace M => ∀ i, x i ∈ s i) =
      Fintype.piFinset (fun i => Finset.univ.filter (· ∈ s i)) := by
    ext x
    simp [Fintype.mem_piFinset]
  rw [hcard, Fintype.card_piFinset]

/-- Source: barton_etheridge_veber2017, sec. 2. -/
theorem multi_conditional_offspring_mean {N' M : ℕ} (α : Fin M → ℝ)
    (P₁ P₂ : Fin N' → DiploidGenotype M) (u : Fin N') :
    (∫ ω, multiOffspringTrait α P₁ P₂ ω u ∂(multiMeiosisLaw N' M)) =
      midparentTrait α P₁ P₂ u := by
  rw [multiMeiosisLaw_eq_pi]
  have hmp : MeasurePreserving (fun ω : Fin N' → MeiosisSpace M => ω u)
      (Measure.pi (fun _ : Fin N' => meiosisLaw M)) (meiosisLaw M) :=
    measurePreserving_eval (fun _ : Fin N' => meiosisLaw M) u
  have hcomp : (∫ ω, traitValue α (offspringGenotype (P₁ u) (P₂ u) (ω u))
      ∂(Measure.pi (fun _ : Fin N' => meiosisLaw M))) =
      ∫ ξ, traitValue α (offspringGenotype (P₁ u) (P₂ u) ξ) ∂(meiosisLaw M) := by
    conv_rhs => rw [← hmp.map_eq]
    rw [integral_map (measurable_pi_apply u).aemeasurable
      (measurable_of_finite _).aestronglyMeasurable]
  exact hcomp.trans (conditional_offspring_mean α (P₁ u) (P₂ u))

/-- Source: barton_etheridge_veber2017, sec. 2. -/
theorem jointSegCharFun_eq_prod {N' M : ℕ} (α : Fin M → ℝ)
    (P₁ P₂ : Fin N' → DiploidGenotype M) (t : Fin N' → ℝ) :
    jointSegCharFun α P₁ P₂ t =
      ((∏ u : Fin N', ∏ k : Fin M,
        Real.cos (t u * α k * alleleDiff (P₁ u) k / 2) *
          Real.cos (t u * α k * alleleDiff (P₂ u) k / 2) : ℝ) : ℂ) := by
  unfold jointSegCharFun
  rw [multiMeiosisLaw_eq_pi]
  have hsplit : ∀ ω : Fin N' → MeiosisSpace M,
      Complex.exp (Complex.I * ((∑ u, t u * multiSegResidual α P₁ P₂ ω u : ℝ) : ℂ)) =
        ∏ u : Fin N',
          Complex.exp ((t u : ℂ) * (segregationResidualDip α (P₁ u) (P₂ u) (ω u) : ℂ) *
            Complex.I) := fun ω => by
    push_cast
    rw [Finset.mul_sum, Complex.exp_sum]
    refine Finset.prod_congr rfl fun u _ => ?_
    congr 1
    dsimp only [multiSegResidual]
    ring
  simp_rw [hsplit]
  have hprod_int := integral_fintype_prod_eq_prod
    (μ := fun _ : Fin N' => meiosisLaw M)
    (fun u ξ => Complex.exp ((t u : ℂ) * (segregationResidualDip α (P₁ u) (P₂ u) ξ : ℂ) *
      Complex.I))
  rw [hprod_int, Complex.ofReal_prod]
  refine Finset.prod_congr rfl fun u _ => ?_
  have hmeas : Measurable (segregationResidualDip α (P₁ u) (P₂ u)) := measurable_of_finite _
  have hcont : Continuous (fun x : ℝ => Complex.exp ((t u : ℂ) * (x : ℂ) * Complex.I)) := by
    fun_prop
  have hcf := segregation_charFun_eq_prod α (P₁ u) (P₂ u) (t u)
  rw [charFun_apply_real, integral_map hmeas.aemeasurable hcont.aestronglyMeasurable] at hcf
  exact hcf

private theorem abs_prod_le_one' {ι : Type*} (s : Finset ι) (b : ι → ℝ)
    (hb : ∀ i ∈ s, |b i| ≤ 1) :
    |∏ i ∈ s, b i| ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.prod_insert hx, abs_mul]
    have hbx : |b x| ≤ 1 := hb x (Finset.mem_insert_self x s)
    have hprod : |∏ i ∈ s, b i| ≤ 1 := ih fun i hi => hb i (Finset.mem_insert_of_mem hi)
    nlinarith [abs_nonneg (b x), abs_nonneg (∏ i ∈ s, b i)]

private theorem abs_prod_sub_prod_le' {ι : Type*} (s : Finset ι) (a b : ι → ℝ)
    (ha : ∀ i ∈ s, |a i| ≤ 1) (hb : ∀ i ∈ s, |b i| ≤ 1) :
    |∏ i ∈ s, a i - ∏ i ∈ s, b i| ≤ ∑ i ∈ s, |a i - b i| := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.prod_insert hx, Finset.prod_insert hx, Finset.sum_insert hx]
    have hax : |a x| ≤ 1 := ha x (Finset.mem_insert_self x s)
    have hprod_b : |∏ i ∈ s, b i| ≤ 1 :=
      abs_prod_le_one' s b fun i hi => hb i (Finset.mem_insert_of_mem hi)
    have hsplit : a x * ∏ i ∈ s, a i - b x * ∏ i ∈ s, b i =
        a x * (∏ i ∈ s, a i - ∏ i ∈ s, b i) + (a x - b x) * ∏ i ∈ s, b i := by ring
    rw [hsplit]
    calc
      |a x * (∏ i ∈ s, a i - ∏ i ∈ s, b i) + (a x - b x) * ∏ i ∈ s, b i|
        ≤ |a x * (∏ i ∈ s, a i - ∏ i ∈ s, b i)| + |(a x - b x) * ∏ i ∈ s, b i| := abs_add_le _ _
      _ = |a x| * |∏ i ∈ s, a i - ∏ i ∈ s, b i| + |a x - b x| * |∏ i ∈ s, b i| := by
          rw [abs_mul, abs_mul]
      _ ≤ 1 * |∏ i ∈ s, a i - ∏ i ∈ s, b i| + |a x - b x| * 1 := by gcongr
      _ = |∏ i ∈ s, a i - ∏ i ∈ s, b i| + |a x - b x| := by ring
      _ ≤ (∑ i ∈ s, |a i - b i|) + |a x - b x| := by
          gcongr
          exact ih (fun i hi => ha i (Finset.mem_insert_of_mem hi))
            (fun i hi => hb i (Finset.mem_insert_of_mem hi))
      _ = |a x - b x| + ∑ i ∈ s, |a i - b i| := add_comm _ _

/-- Source: barton_etheridge_veber2017, sec. 2. -/
theorem jointSegCharFun_gaussian_rate {N' M : ℕ} (α : Fin M → ℝ)
    (P₁ P₂ : Fin N' → DiploidGenotype M) {C B : ℝ}
    (hα : ∀ k, |α k| ≤ C / Real.sqrt M)
    (hδ₁ : ∀ u k, |alleleDiff (P₁ u) k| ≤ B)
    (hδ₂ : ∀ u k, |alleleDiff (P₂ u) k| ≤ B) (t : Fin N' → ℝ) :
    ‖jointSegCharFun α P₁ P₂ t -
        multiGaussCharFun (fun u => condSegVar α (P₁ u) (P₂ u)) t‖ ≤
      (∑ u : Fin N', t u ^ 4) * C ^ 4 * B ^ 4 / (64 * (M : ℝ)) := by
  rw [jointSegCharFun_eq_prod]
  unfold multiGaussCharFun
  rw [← Complex.ofReal_exp, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  have hexp_prod : Real.exp (-(∑ u : Fin N', t u ^ 2 * condSegVar α (P₁ u) (P₂ u) / 2)) =
      ∏ u : Fin N', Real.exp (-(t u ^ 2 * condSegVar α (P₁ u) (P₂ u) / 2)) := by
    rw [← Real.exp_sum, Finset.sum_neg_distrib]
  rw [hexp_prod]
  have hprod := abs_prod_sub_prod_le' Finset.univ
    (fun u => ∏ k : Fin M,
      Real.cos (t u * α k * alleleDiff (P₁ u) k / 2) *
        Real.cos (t u * α k * alleleDiff (P₂ u) k / 2))
    (fun u => Real.exp (-(t u ^ 2 * condSegVar α (P₁ u) (P₂ u) / 2)))
    (fun u _ => abs_prod_le_one' Finset.univ _ fun k _ => by
      rw [abs_mul]
      have h1 := Real.abs_cos_le_one (t u * α k * alleleDiff (P₁ u) k / 2)
      have h2 := Real.abs_cos_le_one (t u * α k * alleleDiff (P₂ u) k / 2)
      nlinarith [abs_nonneg (Real.cos (t u * α k * alleleDiff (P₁ u) k / 2)),
        abs_nonneg (Real.cos (t u * α k * alleleDiff (P₂ u) k / 2))])
    (fun u _ => by
      rw [abs_of_pos (Real.exp_pos _)]
      refine Real.exp_le_one_iff.mpr ?_
      have hv : 0 ≤ condSegVar α (P₁ u) (P₂ u) := by
        unfold condSegVar
        exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun k _ => by positivity)
      nlinarith [sq_nonneg (t u)])
  refine le_trans hprod ?_
  have hsum_eq : (∑ u : Fin N', t u ^ 4) * C ^ 4 * B ^ 4 / (64 * (M : ℝ)) =
      ∑ u : Fin N', t u ^ 4 * C ^ 4 * B ^ 4 / (64 * (M : ℝ)) := by
    rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_div]
  rw [hsum_eq]
  refine Finset.sum_le_sum fun u _ => ?_
  have hu := segregation_charFun_gaussian_rate α (P₁ u) (P₂ u) hα (hδ₁ u) (hδ₂ u) (t u)
  rw [segregation_charFun_eq_prod, ← Complex.ofReal_exp, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs] at hu
  exact hu

/-- Source: barton_etheridge_veber2017, sec. 2. -/
theorem jointSegCharFun_gaussian_sqrt_rate {N' M : ℕ} (hM : 1 ≤ M) (α : Fin M → ℝ)
    (P₁ P₂ : Fin N' → DiploidGenotype M) {C B : ℝ}
    (hα : ∀ k, |α k| ≤ C / Real.sqrt M)
    (hδ₁ : ∀ u k, |alleleDiff (P₁ u) k| ≤ B)
    (hδ₂ : ∀ u k, |alleleDiff (P₂ u) k| ≤ B) (t : Fin N' → ℝ) :
    ‖jointSegCharFun α P₁ P₂ t -
        multiGaussCharFun (fun u => condSegVar α (P₁ u) (P₂ u)) t‖ ≤
      (∑ u : Fin N', t u ^ 4) * C ^ 4 * B ^ 4 / (64 * Real.sqrt M) := by
  refine le_trans (jointSegCharFun_gaussian_rate α P₁ P₂ hα hδ₁ hδ₂ t) ?_
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := Nat.one_le_cast.mpr hM
  have hsqrt_pos : 0 < Real.sqrt M := Real.sqrt_pos.mpr (by linarith)
  have hsqrt_le : Real.sqrt M ≤ (M : ℝ) := by
    have hsq : Real.sqrt M ^ 2 = (M : ℝ) := Real.sq_sqrt (by linarith)
    nlinarith [Real.sqrt_nonneg M]
  have hnum : 0 ≤ (∑ u : Fin N', t u ^ 4) * C ^ 4 * B ^ 4 := by
    refine mul_nonneg (mul_nonneg (Finset.sum_nonneg fun u _ => by positivity) (by positivity))
      (by positivity)
  exact div_le_div_of_nonneg_left hnum (by positivity) (by linarith)

/-- Source: barton_etheridge_veber2017, sec. 2. -/
theorem multiGaussCharFun_lip {N' : ℕ} (v₁ v₂ t : Fin N' → ℝ)
    (hv₁ : ∀ u, 0 ≤ v₁ u) (hv₂ : ∀ u, 0 ≤ v₂ u) :
    ‖multiGaussCharFun v₁ t - multiGaussCharFun v₂ t‖ ≤
      (1 / 2 : ℝ) * ∑ u : Fin N', t u ^ 2 * |v₁ u - v₂ u| := by
  unfold multiGaussCharFun
  rw [← Complex.ofReal_exp, ← Complex.ofReal_exp, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs]
  set a : ℝ := ∑ u : Fin N', t u ^ 2 * v₁ u / 2
  set b : ℝ := ∑ u : Fin N', t u ^ 2 * v₂ u / 2
  have ha : 0 ≤ a := Finset.sum_nonneg fun u _ =>
    div_nonneg (mul_nonneg (sq_nonneg _) (hv₁ u)) (by norm_num)
  have hb : 0 ≤ b := Finset.sum_nonneg fun u _ =>
    div_nonneg (mul_nonneg (sq_nonneg _) (hv₂ u)) (by norm_num)
  have hexp_lip : |Real.exp (-a) - Real.exp (-b)| ≤ |a - b| := by
    have haux : ∀ x y : ℝ, 0 ≤ x → x ≤ y → Real.exp (-x) - Real.exp (-y) ≤ y - x := by
      intro x y hx hxy
      have h1 : Real.exp (-(y - x)) ≥ 1 - (y - x) := by
        linarith [Real.add_one_le_exp (-(y - x))]
      have h2 : Real.exp (-y) = Real.exp (-x) * Real.exp (-(y - x)) := by
        rw [← Real.exp_add]; congr 1; ring
      have h3 : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      have h4 : 0 < Real.exp (-x) := Real.exp_pos _
      rw [h2]
      nlinarith
    rcases le_total a b with hab | hba
    · rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith))),
        abs_of_nonpos (sub_nonpos.mpr hab)]
      linarith [haux a b ha hab]
    · rw [abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_exp.mpr (by linarith))),
        abs_of_nonneg (sub_nonneg.mpr hba)]
      linarith [haux b a hb hba]
  refine le_trans hexp_lip ?_
  have hsub : a - b = (1 / 2 : ℝ) * ∑ u : Fin N', t u ^ 2 * (v₁ u - v₂ u) := by
    dsimp only [a, b]
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => by ring
  rw [hsub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  refine Finset.sum_le_sum fun u _ => ?_
  rw [abs_mul, abs_of_nonneg (sq_nonneg (t u))]

end QuenchedMultivariateCLT

section LindebergAndWasserstein

private theorem abs_integral_pi_sub_le :
    ∀ {n : ℕ} (μ ν : Fin n → Measure ℝ)
      [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)]
      (f : (Fin n → ℝ) → ℝ) (B : ℝ),
      Measurable f → (∀ x, |f x| ≤ B) →
      ∀ (C : Fin n → ℝ),
      (∀ (i : Fin n) (y : Fin n → ℝ),
        |∫ r, f (Function.update y i r) ∂(μ i) - ∫ r, f (Function.update y i r) ∂(ν i)| ≤ C i) →
      |∫ x, f x ∂(Measure.pi μ) - ∫ x, f x ∂(Measure.pi ν)| ≤ ∑ i : Fin n, C i
  | 0, μ, ν, _, _, f, _, _, _, C, _ => by
    have hEq : Measure.pi μ = Measure.pi ν := by
      refine Measure.pi_eq fun s _ => ?_
      simp
    rw [hEq, sub_self, abs_zero, Finset.univ_eq_empty, Finset.sum_empty]
  | n + 1, μ, ν, hμ, hν, f, B, hmeas, hbdd, C, hstep => by
    have hB : 0 ≤ B := le_trans (abs_nonneg _) (hbdd 0)
    let μ' : Fin n → Measure ℝ := fun i => μ i.succ
    let ν' : Fin n → Measure ℝ := fun i => ν i.succ
    have hmpμ := (MeasureTheory.measurePreserving_piFinSuccAbove μ 0).symm
    have hmpν := (MeasureTheory.measurePreserving_piFinSuccAbove ν 0).symm
    have hcons_meas :
        Measurable (fun p : ℝ × (Fin n → ℝ) => (Fin.cons p.1 p.2 : Fin (n + 1) → ℝ)) := by
      have heq : (fun p : ℝ × (Fin n → ℝ) => (Fin.cons p.1 p.2 : Fin (n + 1) → ℝ)) =
          fun p => (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm p := by
        funext p j
        refine Fin.cases ?_ (fun k => ?_) j <;>
          simp [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv]
      rw [heq]
      exact (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm.measurable
    let g : ℝ × (Fin n → ℝ) → ℝ := fun p => f (Fin.cons p.1 p.2)
    have hg_meas : Measurable g := hmeas.comp hcons_meas
    have hg_bdd : ∀ p, ‖g p‖ ≤ B := fun p => by
      rw [Real.norm_eq_abs]; exact hbdd _
    have hIμ : (∫ x, f x ∂(Measure.pi μ)) =
        ∫ x₀, (∫ x', f (Fin.cons x₀ x') ∂(Measure.pi μ')) ∂(μ 0) := by
      rw [← hmpμ.integral_comp']
      have hint : Integrable g ((μ 0).prod (Measure.pi μ')) :=
        Integrable.of_bound hg_meas.aestronglyMeasurable B (Filter.Eventually.of_forall hg_bdd)
      simpa [g, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, Fin.insertNth_zero]
        using MeasureTheory.integral_prod g hint
    have hIν : (∫ x, f x ∂(Measure.pi ν)) =
        ∫ x₀, (∫ x', f (Fin.cons x₀ x') ∂(Measure.pi ν')) ∂(ν 0) := by
      rw [← hmpν.integral_comp']
      have hint : Integrable g ((ν 0).prod (Measure.pi ν')) :=
        Integrable.of_bound hg_meas.aestronglyMeasurable B (Filter.Eventually.of_forall hg_bdd)
      simpa [g, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, Fin.insertNth_zero]
        using MeasureTheory.integral_prod g hint
    let mid : ℝ := ∫ x₀, (∫ x', f (Fin.cons x₀ x') ∂(Measure.pi ν')) ∂(μ 0)
    have htri : |∫ x, f x ∂(Measure.pi μ) - ∫ x, f x ∂(Measure.pi ν)| ≤
        |∫ x, f x ∂(Measure.pi μ) - mid| + |mid - ∫ x, f x ∂(Measure.pi ν)| := by
      have h : (∫ x, f x ∂(Measure.pi μ)) - (∫ x, f x ∂(Measure.pi ν)) =
          ((∫ x, f x ∂(Measure.pi μ)) - mid) + (mid - (∫ x, f x ∂(Measure.pi ν))) := by ring
      rw [h]; exact abs_add_le _ _
    have hterm1 : |∫ x, f x ∂(Measure.pi μ) - mid| ≤ ∑ i : Fin n, C i.succ := by
      rw [hIμ]
      dsimp only [mid]
      have hint1 : Integrable (fun x₀ => ∫ x', f (Fin.cons x₀ x') ∂(Measure.pi μ')) (μ 0) := by
        have hint : Integrable g ((μ 0).prod (Measure.pi μ')) :=
          Integrable.of_bound hg_meas.aestronglyMeasurable B (Filter.Eventually.of_forall hg_bdd)
        exact hint.integral_prod_left
      have hint2 : Integrable (fun x₀ => ∫ x', f (Fin.cons x₀ x') ∂(Measure.pi ν')) (μ 0) := by
        have hint : Integrable g ((μ 0).prod (Measure.pi ν')) :=
          Integrable.of_bound hg_meas.aestronglyMeasurable B (Filter.Eventually.of_forall hg_bdd)
        exact hint.integral_prod_left
      rw [← integral_sub hint1 hint2]
      refine le_trans (abs_integral_le_integral_abs) ?_
      have hpt : ∀ x₀ : ℝ,
          |∫ x', f (Fin.cons x₀ x') ∂(Measure.pi μ') -
            ∫ x', f (Fin.cons x₀ x') ∂(Measure.pi ν')| ≤ ∑ i : Fin n, C i.succ := fun x₀ => by
        refine abs_integral_pi_sub_le μ' ν' (fun x' => f (Fin.cons x₀ x')) B
          (hg_meas.comp (measurable_const.prodMk measurable_id))
          (fun x' => hbdd _) (fun i => C i.succ) fun i y' => ?_
        have hupd : ∀ r : ℝ,
            (Fin.cons x₀ (Function.update y' i r) : Fin (n + 1) → ℝ) =
              Function.update (Fin.cons x₀ y' : Fin (n + 1) → ℝ) i.succ r := fun r => by
          funext j
          refine Fin.cases ?_ (fun k => ?_) j
          · rw [Fin.cons_zero, Function.update_of_ne (Fin.succ_ne_zero i).symm, Fin.cons_zero]
          · by_cases hk : k = i
            · subst hk; simp
            · simp [hk]
        simp_rw [hupd]
        exact hstep i.succ (Fin.cons x₀ y')
      have hle := integral_mono_of_nonneg (μ := μ 0)
        (Filter.Eventually.of_forall fun _ => abs_nonneg _)
        (integrable_const _) (Filter.Eventually.of_forall hpt)
      rw [integral_const, probReal_univ, one_smul] at hle
      exact hle
    have hterm2 : |mid - ∫ x, f x ∂(Measure.pi ν)| ≤ C 0 := by
      rw [hIν]
      dsimp only [mid]
      have hint_m : Integrable g ((μ 0).prod (Measure.pi ν')) :=
        Integrable.of_bound hg_meas.aestronglyMeasurable B (Filter.Eventually.of_forall hg_bdd)
      have hint_n : Integrable g ((ν 0).prod (Measure.pi ν')) :=
        Integrable.of_bound hg_meas.aestronglyMeasurable B (Filter.Eventually.of_forall hg_bdd)
      have hswap_m : (∫ x₀, ∫ x', f (Fin.cons x₀ x') ∂(Measure.pi ν') ∂(μ 0)) =
          ∫ x', ∫ x₀, f (Fin.cons x₀ x') ∂(μ 0) ∂(Measure.pi ν') :=
        MeasureTheory.integral_integral_swap hint_m
      have hswap_n : (∫ x₀, ∫ x', f (Fin.cons x₀ x') ∂(Measure.pi ν') ∂(ν 0)) =
          ∫ x', ∫ x₀, f (Fin.cons x₀ x') ∂(ν 0) ∂(Measure.pi ν') :=
        MeasureTheory.integral_integral_swap hint_n
      rw [hswap_m, hswap_n, ← integral_sub hint_m.integral_prod_right hint_n.integral_prod_right]
      refine le_trans abs_integral_le_integral_abs ?_
      have hpt : ∀ x' : Fin n → ℝ,
          |∫ x₀, f (Fin.cons x₀ x') ∂(μ 0) - ∫ x₀, f (Fin.cons x₀ x') ∂(ν 0)| ≤ C 0 := fun x' => by
        have hupd : ∀ r : ℝ, (Fin.cons r x' : Fin (n + 1) → ℝ) =
            Function.update (Fin.cons 0 x' : Fin (n + 1) → ℝ) 0 r := fun r => by
          funext j
          refine Fin.cases ?_ (fun k => ?_) j
          · simp
          · rw [Fin.cons_succ, Function.update_of_ne (Fin.succ_ne_zero k), Fin.cons_succ]
        have hcongr : (fun r : ℝ => f (Fin.cons r x')) =
            fun r => f (Function.update (Fin.cons 0 x' : Fin (n + 1) → ℝ) 0 r) :=
          funext fun r => congrArg f (hupd r)
        rw [hcongr]
        exact hstep 0 (Fin.cons 0 x')
      have hle := integral_mono_of_nonneg (μ := Measure.pi ν')
        (Filter.Eventually.of_forall fun _ => abs_nonneg _)
        (integrable_const _) (Filter.Eventually.of_forall hpt)
      rw [integral_const, probReal_univ, one_smul] at hle
      exact hle
    rw [Fin.sum_univ_succ]
    linarith

private theorem taylor_order_two_bound {g g' g'' : ℝ → ℝ} {L₂ : ℝ} (_hL₂ : 0 ≤ L₂)
    (hg : ∀ x, HasDerivAt g (g' x) x)
    (hg' : ∀ x, HasDerivAt g' (g'' x) x)
    (hbdd : ∀ x, |g'' x| ≤ L₂) (x r : ℝ) :
    |g (x + r) - g x - g' x * r| ≤ L₂ / 2 * r ^ 2 := by
  suffices hnonneg : ∀ (f f' f'' : ℝ → ℝ),
      (∀ t, HasDerivAt f (f' t) t) → (∀ t, HasDerivAt f' (f'' t) t) →
      (∀ t, |f'' t| ≤ L₂) → ∀ t ≥ 0, |f t - f 0 - f' 0 * t| ≤ L₂ / 2 * t ^ 2 by
    rcases le_total 0 r with hr | hr
    · have h := hnonneg (fun t => g (x + t)) (fun t => g' (x + t)) (fun t => g'' (x + t))
        (fun t => ((hg (x + t)).comp t ((hasDerivAt_id' t).const_add x)).congr_deriv (by ring))
        (fun t => ((hg' (x + t)).comp t ((hasDerivAt_id' t).const_add x)).congr_deriv (by ring))
        (fun t => hbdd (x + t)) r hr
      simpa using h
    · have h := hnonneg (fun t => g (x - t)) (fun t => -g' (x - t)) (fun t => g'' (x - t))
        (fun t => by
          have hd := (hg (x - t)).comp t ((hasDerivAt_id' t).const_sub x)
          exact hd.congr_deriv (by ring))
        (fun t => by
          have hd := ((hg' (x - t)).comp t ((hasDerivAt_id' t).const_sub x)).neg
          exact hd.congr_deriv (by ring))
        (fun t => hbdd (x - t)) (-r) (neg_nonneg.mpr hr)
      have h1 : x - (-r) = x + r := by ring
      have h2 : (-r) ^ 2 = r ^ 2 := by ring
      have h3 : g (x - (-r)) - g (x - 0) - -g' (x - 0) * (-r) = g (x + r) - g x - g' x * r := by
        rw [h1, sub_zero]; ring
      rw [h3, h2] at h
      exact h
  intro f f' f'' hf hf' hfb t ht
  have haux : ∀ (s : ℝ), (s = 1 ∨ s = -1) →
      0 ≤ L₂ / 2 * t ^ 2 - s * (f t - f 0 - f' 0 * t) := by
    intro s hs
    let φ : ℝ → ℝ := fun u => L₂ / 2 * u ^ 2 - s * (f u - f 0 - f' 0 * u)
    let φ' : ℝ → ℝ := fun u => L₂ * u - s * (f' u - f' 0)
    have hφ : ∀ u, HasDerivAt φ (φ' u) u := fun u => by
      have h1 : HasDerivAt (fun z : ℝ => L₂ / 2 * z ^ 2) (L₂ * u) u :=
        ((hasDerivAt_pow 2 u).const_mul (L₂ / 2)).congr_deriv (by ring)
      have h2 : HasDerivAt (fun z : ℝ => f z - f 0 - f' 0 * z) (f' u - f' 0) u := by
        have ha := (hf u).sub (hasDerivAt_const u (f 0))
        have hb := (hasDerivAt_id' u).const_mul (f' 0)
        exact (ha.sub hb).congr_deriv (by ring)
      exact h1.sub (h2.const_mul s)
    have hφ' : ∀ u, HasDerivAt φ' (L₂ - s * f'' u) u := fun u => by
      have h1 : HasDerivAt (fun z : ℝ => L₂ * z) L₂ u :=
        ((hasDerivAt_id' u).const_mul L₂).congr_deriv (mul_one _)
      have h2 : HasDerivAt (fun z : ℝ => f' z - f' 0) (f'' u) u :=
        ((hf' u).sub (hasDerivAt_const u (f' 0))).congr_deriv (sub_zero _)
      exact h1.sub (h2.const_mul s)
    have hφ'_nn : ∀ u ≥ 0, 0 ≤ φ' u := fun u hu => by
      have hmono : MonotoneOn φ' (Set.Ici 0) := by
        refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
        · exact (continuous_iff_continuousAt.mpr fun z => (hφ' z).continuousAt).continuousOn
        · exact fun z _ => (hφ' z).differentiableAt.differentiableWithinAt
        · intro z _
          rw [(hφ' z).deriv]
          have hbz := hfb z
          rcases hs with rfl | rfl <;> linarith [abs_le.mp hbz]
      have h0 : φ' 0 ≤ φ' u := hmono (le_rfl : (0 : ℝ) ∈ Set.Ici 0) hu hu
      dsimp only [φ'] at h0 ⊢
      linarith
    have hφ_mono : MonotoneOn φ (Set.Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
      · exact (continuous_iff_continuousAt.mpr fun z => (hφ z).continuousAt).continuousOn
      · exact fun z _ => (hφ z).differentiableAt.differentiableWithinAt
      · intro z hz
        rw [(hφ z).deriv]
        rw [interior_Ici] at hz
        exact hφ'_nn z (le_of_lt hz)
    have h0 : φ 0 ≤ φ t := hφ_mono (le_rfl : (0 : ℝ) ∈ Set.Ici 0) ht ht
    dsimp only [φ] at h0 ⊢
    linarith
  rw [abs_le]
  have hpos := haux 1 (Or.inl rfl)
  have hneg := haux (-1) (Or.inr rfl)
  constructor <;> linarith

private theorem taylor_order_three_bound {g g' g'' : ℝ → ℝ} {L₃ : ℝ} (_hL₃ : 0 ≤ L₃)
    (hg : ∀ x, HasDerivAt g (g' x) x)
    (hg' : ∀ x, HasDerivAt g' (g'' x) x)
    (hlip : ∀ x y, |g'' x - g'' y| ≤ L₃ * |x - y|) (x r : ℝ) :
    |g (x + r) - g x - g' x * r - g'' x / 2 * r ^ 2| ≤ L₃ / 6 * |r| ^ 3 := by
  suffices hnonneg : ∀ (f f' f'' : ℝ → ℝ),
      (∀ t, HasDerivAt f (f' t) t) → (∀ t, HasDerivAt f' (f'' t) t) →
      (∀ t, |f'' t - f'' 0| ≤ L₃ * |t|) →
      ∀ t ≥ 0, |f t - f 0 - f' 0 * t - f'' 0 / 2 * t ^ 2| ≤ L₃ / 6 * t ^ 3 by
    rcases le_total 0 r with hr | hr
    · have h := hnonneg (fun t => g (x + t)) (fun t => g' (x + t)) (fun t => g'' (x + t))
        (fun t => ((hg (x + t)).comp t ((hasDerivAt_id' t).const_add x)).congr_deriv (by ring))
        (fun t => ((hg' (x + t)).comp t ((hasDerivAt_id' t).const_add x)).congr_deriv (by ring))
        (fun t => by simpa using hlip (x + t) x) r hr
      rw [abs_of_nonneg hr]
      simpa using h
    · have h := hnonneg (fun t => g (x - t)) (fun t => -g' (x - t)) (fun t => g'' (x - t))
        (fun t => by
          have hd := (hg (x - t)).comp t ((hasDerivAt_id' t).const_sub x)
          exact hd.congr_deriv (by ring))
        (fun t => by
          have hd := ((hg' (x - t)).comp t ((hasDerivAt_id' t).const_sub x)).neg
          exact hd.congr_deriv (by ring))
        (fun t => by
          have h1 := hlip (x - t) x
          simpa [sub_sub_cancel_left, abs_neg] using h1) (-r) (neg_nonneg.mpr hr)
      rw [abs_of_nonpos hr]
      have h1 : x - (-r) = x + r := by ring
      have h2 : (-r) ^ 2 = r ^ 2 := by ring
      have h3 : g (x - (-r)) - g (x - 0) - -g' (x - 0) * (-r) - g'' (x - 0) / 2 * (-r) ^ 2 =
          g (x + r) - g x - g' x * r - g'' x / 2 * r ^ 2 := by
        rw [h1, h2, sub_zero]; ring
      rw [h3] at h
      exact h
  intro f f' f'' hf hf' hfl t ht
  have haux : ∀ (s : ℝ), (s = 1 ∨ s = -1) →
      0 ≤ L₃ / 6 * t ^ 3 - s * (f t - f 0 - f' 0 * t - f'' 0 / 2 * t ^ 2) := by
    intro s hs
    let φ : ℝ → ℝ := fun u => L₃ / 6 * u ^ 3 - s * (f u - f 0 - f' 0 * u - f'' 0 / 2 * u ^ 2)
    let φ' : ℝ → ℝ := fun u => L₃ / 2 * u ^ 2 - s * (f' u - f' 0 - f'' 0 * u)
    let φ'' : ℝ → ℝ := fun u => L₃ * u - s * (f'' u - f'' 0)
    have hφ : ∀ u, HasDerivAt φ (φ' u) u := fun u => by
      have h1 : HasDerivAt (fun z : ℝ => L₃ / 6 * z ^ 3) (L₃ / 2 * u ^ 2) u :=
        ((hasDerivAt_pow 3 u).const_mul (L₃ / 6)).congr_deriv (by ring)
      have h2 : HasDerivAt (fun z : ℝ => f z - f 0 - f' 0 * z - f'' 0 / 2 * z ^ 2)
          (f' u - f' 0 - f'' 0 * u) u := by
        have ha := (hf u).sub (hasDerivAt_const u (f 0))
        have hb := (hasDerivAt_id' u).const_mul (f' 0)
        have hc : HasDerivAt (fun z : ℝ => f'' 0 / 2 * z ^ 2) (f'' 0 * u) u :=
          ((hasDerivAt_pow 2 u).const_mul (f'' 0 / 2)).congr_deriv (by ring)
        exact ((ha.sub hb).sub hc).congr_deriv (by ring)
      exact h1.sub (h2.const_mul s)
    have hφ' : ∀ u, HasDerivAt φ' (φ'' u) u := fun u => by
      have h1 : HasDerivAt (fun z : ℝ => L₃ / 2 * z ^ 2) (L₃ * u) u :=
        ((hasDerivAt_pow 2 u).const_mul (L₃ / 2)).congr_deriv (by ring)
      have h2 : HasDerivAt (fun z : ℝ => f' z - f' 0 - f'' 0 * z) (f'' u - f'' 0) u := by
        have ha := (hf' u).sub (hasDerivAt_const u (f' 0))
        have hb := (hasDerivAt_id' u).const_mul (f'' 0)
        exact (ha.sub hb).congr_deriv (by ring)
      exact h1.sub (h2.const_mul s)
    have hφ''_nn : ∀ u ≥ 0, 0 ≤ φ'' u := fun u hu => by
      dsimp only [φ'']
      have hlu := hfl u
      rw [abs_of_nonneg hu] at hlu
      rcases hs with rfl | rfl <;> linarith [abs_le.mp hlu]
    have hφ'_nn : ∀ u ≥ 0, 0 ≤ φ' u := fun u hu => by
      have hmono : MonotoneOn φ' (Set.Ici 0) := by
        refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
        · exact (continuous_iff_continuousAt.mpr fun z => (hφ' z).continuousAt).continuousOn
        · exact fun z _ => (hφ' z).differentiableAt.differentiableWithinAt
        · intro z hz
          rw [(hφ' z).deriv]
          rw [interior_Ici] at hz
          exact hφ''_nn z (le_of_lt hz)
      have h0 : φ' 0 ≤ φ' u := hmono (le_rfl : (0 : ℝ) ∈ Set.Ici 0) hu hu
      dsimp only [φ'] at h0 ⊢
      linarith
    have hφ_mono : MonotoneOn φ (Set.Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
      · exact (continuous_iff_continuousAt.mpr fun z => (hφ z).continuousAt).continuousOn
      · exact fun z _ => (hφ z).differentiableAt.differentiableWithinAt
      · intro z hz
        rw [(hφ z).deriv]
        rw [interior_Ici] at hz
        exact hφ'_nn z (le_of_lt hz)
    have h0 : φ 0 ≤ φ t := hφ_mono (le_rfl : (0 : ℝ) ∈ Set.Ici 0) ht ht
    dsimp only [φ] at h0 ⊢
    linarith
  rw [abs_le]
  have hpos := haux 1 (Or.inl rfl)
  have hneg := haux (-1) (Or.inr rfl)
  constructor <;> linarith

private theorem integral_sq_gaussianReal (v : ℝ≥0) :
    (∫ x, x ^ 2 ∂(gaussianReal 0 v)) = (v : ℝ) := by
  have hvar := variance_fun_id_gaussianReal (μ := 0) (v := v)
  have hmem : MemLp (fun x : ℝ => x) 2 (gaussianReal 0 v) := memLp_id_gaussianReal 2
  rw [variance_eq_integral hmem.aemeasurable, integral_id_gaussianReal] at hvar
  simpa using hvar

private theorem integral_abs_gaussianReal_std_le_one :
    (∫ z, |z| ∂(gaussianReal 0 1)) ≤ 1 := by
  have hmem : MemLp (fun z : ℝ => |z|) (ENNReal.ofReal 2) (gaussianReal 0 1) := by
    have h1 : MemLp (fun z : ℝ => z) 2 (gaussianReal 0 1) := memLp_id_gaussianReal 2
    simpa [ENNReal.ofReal_ofNat] using h1.norm
  have h1mem : MemLp (fun _ : ℝ => (1 : ℝ)) (ENNReal.ofReal 2) (gaussianReal 0 1) :=
    memLp_const 1
  have hcs := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := gaussianReal 0 1)
    Real.HolderConjugate.two_two (Filter.Eventually.of_forall fun _ => by norm_num)
    (Filter.Eventually.of_forall fun _ => abs_nonneg _) h1mem hmem
  have hsq : (∫ z, |z| ^ (2 : ℝ) ∂(gaussianReal 0 1)) = 1 := by
    have heq : (fun z : ℝ => |z| ^ (2 : ℝ)) = fun z => z ^ 2 := by
      funext z
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs]
    rw [heq, integral_sq_gaussianReal 1]
    simp
  rw [hsq] at hcs
  simpa using hcs

private theorem integral_abs_cube_gaussianReal_std_le_two :
    (∫ z, |z| ^ 3 ∂(gaussianReal 0 1)) ≤ 2 := by
  have hmem3 : Integrable (fun z : ℝ => |z| ^ 3) (gaussianReal 0 1) := by
    have h := (memLp_id_gaussianReal (μ := 0) (v := 1) 3).integrable_norm_pow (by norm_num)
    simpa using h
  rw [integral_gaussianReal_eq_integral_smul (hv := one_ne_zero)]
  have hsplit : (∫ z : ℝ, gaussianPDFReal 0 1 z • |z| ^ 3) =
      (Real.sqrt (2 * Real.pi))⁻¹ *
        ∫ z : ℝ, |z| ^ 3 * Real.exp (-(z ^ 2) / 2) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    dsimp only
    rw [smul_eq_mul, gaussianPDFReal_def]
    simp only [NNReal.coe_one, mul_one, sub_zero]
    ring
  rw [hsplit]
  have hint_all : Integrable (fun z : ℝ => |z| ^ 3 * Real.exp (-(z ^ 2) / 2)) volume := by
    have hnn_eq : (fun z : ℝ => ((gaussianPDFReal 0 1 z).toNNReal : ℝ≥0∞)) = gaussianPDF 0 1 := by
      funext z
      rw [gaussianPDF, ENNReal.ofReal]
    have h := (integrable_withDensity_iff_integrable_smul₀
      (f := fun z : ℝ => (gaussianPDFReal 0 1 z).toNNReal)
      (measurable_gaussianPDFReal 0 1).real_toNNReal.aemeasurable).mp (by
        rw [hnn_eq, ← gaussianReal_of_var_ne_zero 0 one_ne_zero]; exact hmem3)
    have hconst : Integrable (fun z : ℝ => Real.sqrt (2 * Real.pi) *
        (gaussianPDFReal 0 1 z * |z| ^ 3)) volume := by
      refine (h.const_mul (Real.sqrt (2 * Real.pi))).congr ?_
      filter_upwards with z
      rw [NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal _ (gaussianPDFReal_nonneg 0 1 z)]
    refine hconst.congr ?_
    filter_upwards with z
    rw [gaussianPDFReal_def]
    simp only [NNReal.coe_one, mul_one, sub_zero]
    have hpos : Real.sqrt (2 * Real.pi) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by positivity))
    field_simp [hpos]
  have hIoi : (∫ z in Set.Ioi (0 : ℝ), z ^ 3 * Real.exp (-(z ^ 2) / 2)) = 2 := by
    have hd : ∀ z ∈ Set.Ici (0 : ℝ),
        HasDerivAt (fun x : ℝ => -(x ^ 2 + 2) * Real.exp (-(x ^ 2) / 2))
          (z ^ 3 * Real.exp (-(z ^ 2) / 2)) z := fun z _ => by
      have h1 : HasDerivAt (fun x : ℝ => -(x ^ 2 + 2)) (-2 * z) z := by
        exact (((hasDerivAt_pow 2 z).add (hasDerivAt_const z 2)).neg).congr_deriv (by ring)
      have h2 : HasDerivAt (fun x : ℝ => Real.exp (-(x ^ 2) / 2))
          (-z * Real.exp (-(z ^ 2) / 2)) z := by
        have harg : HasDerivAt (fun x : ℝ => -(x ^ 2) / 2) (-z) z :=
          (((hasDerivAt_pow 2 z).neg).div_const 2).congr_deriv (by ring)
        exact (harg.exp).congr_deriv (by ring)
      exact (h1.mul h2).congr_deriv (by ring)
    have hlim : Tendsto (fun x : ℝ => -(x ^ 2 + 2) * Real.exp (-(x ^ 2) / 2)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun y : ℝ => (2 * y + 2) * Real.exp (-y)) atTop (𝓝 0) := by
        have ha : Tendsto (fun y : ℝ => y * Real.exp (-y)) atTop (𝓝 0) := by
          simpa using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
        have hb : Tendsto (fun y : ℝ => Real.exp (-y)) atTop (𝓝 0) :=
          Real.tendsto_exp_neg_atTop_nhds_zero
        have hc := (ha.const_mul 2).add (hb.const_mul 2)
        simpa [add_mul, mul_assoc] using hc
      have hsq : Tendsto (fun x : ℝ => x ^ 2 / 2) atTop atTop :=
        ((tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0)).atTop_div_const (by norm_num))
      have hcomp := (h1.comp hsq).neg
      rw [neg_zero] at hcomp
      refine hcomp.congr fun x => ?_
      simp only [Function.comp_apply]
      have harg : -(x ^ 2 / 2) = -(x ^ 2) / 2 := by ring
      rw [harg]
      ring
    have hint_pos : IntegrableOn (fun z : ℝ => z ^ 3 * Real.exp (-(z ^ 2) / 2)) (Set.Ioi 0) := by
      refine hint_all.integrableOn.congr_fun (fun z hz => ?_) measurableSet_Ioi
      dsimp only
      rw [abs_of_pos hz]
    have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hd hint_pos hlim
    simpa using hftc
  have hfull : (∫ z : ℝ, |z| ^ 3 * Real.exp (-(z ^ 2) / 2)) = 4 := by
    have hsplit2 := integral_add_compl (s := Set.Ioi (0 : ℝ)) measurableSet_Ioi hint_all
    have hpos_part : (∫ z in Set.Ioi (0 : ℝ), |z| ^ 3 * Real.exp (-(z ^ 2) / 2)) = 2 := by
      refine (setIntegral_congr_fun measurableSet_Ioi fun z hz => ?_).trans hIoi
      rw [abs_of_pos hz]
    have hneg_part : (∫ z in (Set.Ioi (0 : ℝ))ᶜ, |z| ^ 3 * Real.exp (-(z ^ 2) / 2)) = 2 := by
      have hIic : (Set.Ioi (0 : ℝ))ᶜ = Set.Iic (-0) := by rw [neg_zero]; exact Set.compl_Ioi
      rw [hIic, ← integral_comp_neg_Ioi (c := (0 : ℝ))]
      refine (setIntegral_congr_fun measurableSet_Ioi fun z hz => ?_).trans hIoi
      simp [abs_neg, abs_of_pos hz]
    linarith
  rw [hfull]
  have hpi : 4 ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
  have hsqrt_ge : 2 ≤ Real.sqrt (2 * Real.pi) := by
    have h4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    calc
      (2 : ℝ) = Real.sqrt 4 := h4.symm
      _ ≤ Real.sqrt (2 * Real.pi) := Real.sqrt_le_sqrt hpi
  have hinv_le : (Real.sqrt (2 * Real.pi))⁻¹ ≤ (2 : ℝ)⁻¹ :=
    inv_anti₀ (by norm_num) hsqrt_ge
  linarith

private theorem integral_abs_cube_gaussianReal_le (a : ℝ) :
    (∫ r, |r| ^ 3 ∂(gaussianReal 0 (a ^ 2).toNNReal)) ≤ 2 * |a| ^ 3 := by
  by_cases ha : a = 0
  · subst ha
    simp [gaussianReal_zero_var]
  · have hmap : (gaussianReal 0 1).map (fun z : ℝ => a * z) =
        gaussianReal 0 (a ^ 2).toNNReal := by
      rw [gaussianReal_map_const_mul]
      congr 1
      · ring
      · ext
        simp [Real.coe_toNNReal _ (sq_nonneg a)]
    rw [← hmap, integral_map (by fun_prop) (by fun_prop)]
    have heq : (fun z : ℝ => |a * z| ^ 3) = fun z => |a| ^ 3 * |z| ^ 3 := by
      funext z; rw [abs_mul, mul_pow]
    rw [heq, integral_const_mul]
    have hpos : 0 ≤ |a| ^ 3 := by positivity
    nlinarith [integral_abs_cube_gaussianReal_std_le_two]

private noncomputable def rademacherMeasure (a : ℝ) : Measure ℝ :=
  (PMF.uniformOfFintype Bool).toMeasure.map (fun b => a * (if b then (1 : ℝ) else -1))

private instance rademacherMeasure_isProb (a : ℝ) :
    IsProbabilityMeasure (rademacherMeasure a) := by
  unfold rademacherMeasure
  constructor
  rw [Measure.map_apply (measurable_of_finite _) MeasurableSet.univ, Set.preimage_univ]
  exact measure_univ

private theorem integral_rademacherMeasure (a : ℝ) (f : ℝ → ℝ) (hf : Measurable f) :
    (∫ r, f r ∂(rademacherMeasure a)) = (f a + f (-a)) / 2 := by
  unfold rademacherMeasure
  rw [integral_map (measurable_of_finite _).aemeasurable hf.aestronglyMeasurable,
    PMF.integral_eq_sum]
  simp only [PMF.uniformOfFintype_apply, Fintype.card_bool, ENNReal.toReal_inv,
    Fintype.sum_bool, smul_eq_mul, ite_true, ite_false,
    Bool.false_eq_true, mul_one, mul_neg, Nat.cast_ofNat, ENNReal.toReal_ofNat]
  ring

private theorem one_step_lindeberg_bound {g g' g'' : ℝ → ℝ} {L₃ : ℝ} (hL₃ : 0 ≤ L₃)
    (hg : ∀ x, HasDerivAt g (g' x) x)
    (hg' : ∀ x, HasDerivAt g' (g'' x) x)
    (hlip : ∀ x y, |g'' x - g'' y| ≤ L₃ * |x - y|)
    (hbdd : ∃ K, ∀ x, |g x| ≤ K) (x a : ℝ) :
    |∫ r, g (x + r) ∂(rademacherMeasure a) -
      ∫ r, g (x + r) ∂(gaussianReal 0 (a ^ 2).toNNReal)| ≤
      L₃ / 2 * |a| ^ 3 := by
  rcases hbdd with ⟨K, hK⟩
  have hg_cont : Continuous g := continuous_iff_continuousAt.mpr fun z => (hg z).continuousAt
  have hg_meas : Measurable (fun r => g (x + r)) := hg_cont.measurable.comp (by fun_prop)
  set v : ℝ≥0 := (a ^ 2).toNNReal
  have hv_coe : (v : ℝ) = a ^ 2 := Real.coe_toNNReal _ (sq_nonneg a)
  let poly : ℝ → ℝ := fun r => g x + g' x * r + g'' x / 2 * r ^ 2
  have h1_int : Integrable (fun _ : ℝ => g x) (gaussianReal 0 v) := integrable_const _
  have h2_int : Integrable (fun r : ℝ => g' x * r) (gaussianReal 0 v) :=
    ((memLp_id_gaussianReal (μ := 0) (v := v) 1).integrable le_rfl).const_mul _
  have h12_int : Integrable (fun r : ℝ => g x + g' x * r) (gaussianReal 0 v) :=
    h1_int.add h2_int
  have h3_int : Integrable (fun r : ℝ => g'' x / 2 * r ^ 2) (gaussianReal 0 v) := by
    have hsq : Integrable (fun r : ℝ => r ^ 2) (gaussianReal 0 v) := by
      have h := (memLp_id_gaussianReal (μ := 0) (v := v) 2).integrable_norm_pow (by norm_num)
      simpa [sq_abs] using h
    exact hsq.const_mul _
  have hpoly_int_g : Integrable poly (gaussianReal 0 v) := h12_int.add h3_int
  have hpoly_eq_g : (∫ r, poly r ∂(gaussianReal 0 v)) = g x + g'' x / 2 * a ^ 2 := by
    dsimp only [poly]
    rw [integral_add h12_int h3_int, integral_add h1_int h2_int,
      integral_const, probReal_univ, one_smul,
      integral_const_mul, integral_const_mul,
      show (∫ r, r ∂(gaussianReal 0 v)) = 0 from integral_id_gaussianReal,
      integral_sq_gaussianReal, hv_coe]
    ring
  have hpoly_eq_r : (∫ r, poly r ∂(rademacherMeasure a)) = g x + g'' x / 2 * a ^ 2 := by
    rw [integral_rademacherMeasure a poly (by fun_prop)]
    dsimp only [poly]
    ring
  have hR_err : |∫ r, g (x + r) ∂(rademacherMeasure a) - (g x + g'' x / 2 * a ^ 2)| ≤
      L₃ / 6 * |a| ^ 3 := by
    rw [integral_rademacherMeasure a (fun r => g (x + r)) hg_meas]
    have h1 := taylor_order_three_bound hL₃ hg hg' hlip x a
    have h2 := taylor_order_three_bound hL₃ hg hg' hlip x (-a)
    rw [abs_neg] at h2
    have hsplit : (g (x + a) + g (x + -a)) / 2 - (g x + g'' x / 2 * a ^ 2) =
        ((g (x + a) - g x - g' x * a - g'' x / 2 * a ^ 2) +
         (g (x + -a) - g x - g' x * (-a) - g'' x / 2 * (-a) ^ 2)) / 2 := by ring
    rw [hsplit, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hadd := abs_add_le
      (g (x + a) - g x - g' x * a - g'' x / 2 * a ^ 2)
      (g (x + -a) - g x - g' x * (-a) - g'' x / 2 * (-a) ^ 2)
    linarith
  have hG_err : |∫ r, g (x + r) ∂(gaussianReal 0 v) - (g x + g'' x / 2 * a ^ 2)| ≤
      L₃ / 3 * |a| ^ 3 := by
    rw [← hpoly_eq_g]
    have hg_int : Integrable (fun r => g (x + r)) (gaussianReal 0 v) :=
      Integrable.of_bound hg_meas.aestronglyMeasurable K
        (Filter.Eventually.of_forall fun r => by rw [Real.norm_eq_abs]; exact hK _)
    rw [← integral_sub hg_int hpoly_int_g]
    refine le_trans abs_integral_le_integral_abs ?_
    have hcube_int : Integrable (fun r : ℝ => L₃ / 6 * |r| ^ 3) (gaussianReal 0 v) := by
      have h := (memLp_id_gaussianReal (μ := 0) (v := v) 3).integrable_norm_pow (by norm_num)
      exact (h.congr (Filter.Eventually.of_forall fun r => by simp)).const_mul _
    have hpt : ∀ r : ℝ, |g (x + r) - poly r| ≤ L₃ / 6 * |r| ^ 3 := fun r => by
      have h := taylor_order_three_bound hL₃ hg hg' hlip x r
      have heq : g (x + r) - poly r = g (x + r) - g x - g' x * r - g'' x / 2 * r ^ 2 := by
        dsimp only [poly]; ring
      rw [heq]
      exact h
    have hmono := integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => abs_nonneg _)
      hcube_int (Filter.Eventually.of_forall hpt)
    rw [integral_const_mul] at hmono
    have h3 := integral_abs_cube_gaussianReal_le a
    nlinarith
  have htri : |∫ r, g (x + r) ∂(rademacherMeasure a) - ∫ r, g (x + r) ∂(gaussianReal 0 v)| ≤
      |∫ r, g (x + r) ∂(rademacherMeasure a) - (g x + g'' x / 2 * a ^ 2)| +
      |∫ r, g (x + r) ∂(gaussianReal 0 v) - (g x + g'' x / 2 * a ^ 2)| := by
    have h : (∫ r, g (x + r) ∂(rademacherMeasure a)) - (∫ r, g (x + r) ∂(gaussianReal 0 v)) =
        ((∫ r, g (x + r) ∂(rademacherMeasure a)) - (g x + g'' x / 2 * a ^ 2)) -
        ((∫ r, g (x + r) ∂(gaussianReal 0 v)) - (g x + g'' x / 2 * a ^ 2)) := by ring
    rw [h]
    exact abs_sub _ _
  linarith

private theorem sum_pi_gaussianReal {n : ℕ} (v : Fin n → ℝ≥0) :
    (Measure.pi (fun i => gaussianReal 0 (v i))).map (fun z : Fin n → ℝ => ∑ i, z i) =
      gaussianReal 0 (∑ i, v i) := by
  induction n with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.sum_empty, gaussianReal_zero_var]
    ext s hs
    rw [Measure.map_apply (by fun_prop) hs, Measure.dirac_apply' _ hs]
    by_cases h0 : (0 : ℝ) ∈ s
    · simp [Set.preimage, h0]
    · simp [Set.preimage, h0]
  | succ k ih =>
    have hmp := (MeasureTheory.measurePreserving_piFinSuccAbove
      (fun i : Fin (k + 1) => gaussianReal 0 (v i)) 0).symm
    have hcomp : (fun z : Fin (k + 1) → ℝ => ∑ i, z i) ∘
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) 0).symm =
        (fun p : ℝ × (Fin k → ℝ) => p.1 + ∑ i : Fin k, p.2 i) := by
      funext p
      simp [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
        Fin.sum_univ_succ]
    rw [← hmp.map_eq, Measure.map_map (by fun_prop) (by fun_prop), hcomp]
    have hprod_map :
        ((gaussianReal 0 (v 0)).prod
            (Measure.pi (fun i : Fin k => gaussianReal 0 (v i.succ)))).map
          (fun p : ℝ × (Fin k → ℝ) => p.1 + ∑ i : Fin k, p.2 i) =
        ((gaussianReal 0 (v 0)).prod
            ((Measure.pi (fun i : Fin k => gaussianReal 0 (v i.succ))).map
              (fun z : Fin k → ℝ => ∑ i : Fin k, z i))).map
          (fun p : ℝ × ℝ => p.1 + p.2) := by
      have h1 : ((gaussianReal 0 (v 0)).prod
          ((Measure.pi (fun i : Fin k => gaussianReal 0 (v i.succ))).map
            (fun z : Fin k → ℝ => ∑ i : Fin k, z i))) =
          ((gaussianReal 0 (v 0)).prod
            (Measure.pi (fun i : Fin k => gaussianReal 0 (v i.succ)))).map
            (Prod.map id (fun z : Fin k → ℝ => ∑ i : Fin k, z i)) := by
        rw [← Measure.map_prod_map (gaussianReal 0 (v 0))
            (Measure.pi (fun i : Fin k => gaussianReal 0 (v i.succ)))
            (f := id) (g := fun z : Fin k → ℝ => ∑ i : Fin k, z i) (by fun_prop) (by fun_prop),
          Measure.map_id]
      rw [h1, Measure.map_map (by fun_prop) (by fun_prop)]
      rfl
    have hsucc : (fun i : Fin k => gaussianReal 0 (v (Fin.succAbove 0 i))) =
        fun i : Fin k => gaussianReal 0 (v i.succ) := by
      funext i; rw [Fin.succAbove_zero]
    rw [hsucc, hprod_map, ih (fun i => v i.succ)]
    have hconv := gaussianReal_conv_gaussianReal (m₁ := 0) (m₂ := 0)
      (v₁ := v 0) (v₂ := ∑ i : Fin k, v i.succ)
    rw [Measure.conv] at hconv
    simpa [Fin.sum_univ_succ] using hconv

private theorem map_meiosisLaw_segResidual_eq_sum_rademacher {M : ℕ}
    (α : Fin M → ℝ) (P₁ P₂ : DiploidGenotype M) :
    let a : Fin (M + M) → ℝ := Fin.append
      (fun k => α k * alleleDiff P₁ k / 2) (fun k => α k * alleleDiff P₂ k / 2)
    (meiosisLaw M).map (segregationResidualDip α P₁ P₂) =
      (Measure.pi (fun j : Fin (M + M) => rademacherMeasure (a j))).map (fun z => ∑ j, z j) := by
  classical
  intro a
  let e : MeiosisSpace M ≃ (Fin (M + M) → Bool) :=
    (Equiv.sumArrowEquivProdArrow (Fin M) (Fin M) Bool).symm.trans
      (Equiv.arrowCongr finSumFinEquiv (Equiv.refl Bool))
  have hpi_bool : (PMF.uniformOfFintype (Fin (M + M) → Bool)).toMeasure =
      Measure.pi (fun _ : Fin (M + M) => (PMF.uniformOfFintype Bool).toMeasure) := by
    refine (Measure.pi_eq fun s _ => ?_).symm
    rw [PMF.toMeasure_apply_fintype]
    have hcard_fn : Fintype.card (Fin (M + M) → Bool) = 2 ^ (M + M) := by
      simp
    have hL : (∑ x : Fin (M + M) → Bool,
        (Set.univ.pi s).indicator (PMF.uniformOfFintype (Fin (M + M) → Bool)) x) =
        ((Finset.univ.filter (fun x : Fin (M + M) → Bool => ∀ i, x i ∈ s i)).card : ℝ≥0∞) *
          ((2 : ℝ≥0∞)⁻¹) ^ (M + M) := by
      have hind : ∀ x : Fin (M + M) → Bool,
          (Set.univ.pi s).indicator (PMF.uniformOfFintype (Fin (M + M) → Bool)) x =
            (Set.univ.pi s).indicator (fun _ => ((2 ^ (M + M) : ℕ) : ℝ≥0∞)⁻¹) x := fun x => by
        simp only [Set.indicator]
        split_ifs <;> simp [PMF.uniformOfFintype_apply, hcard_fn]
      simp_rw [hind]
      rw [Finset.sum_indicator_eq_sum_filter, Finset.sum_const, nsmul_eq_mul]
      congr 1
      · congr 2; ext x; simp
      · push_cast; rw [ENNReal.inv_pow]
    have hR : (∏ i : Fin (M + M), (PMF.uniformOfFintype Bool).toMeasure (s i)) =
        (∏ i : Fin (M + M), ((Finset.univ.filter (· ∈ s i)).card : ℝ≥0∞)) *
          ((2 : ℝ≥0∞)⁻¹) ^ (M + M) := by
      have h1 : ∀ i : Fin (M + M), (PMF.uniformOfFintype Bool).toMeasure (s i) =
          ((Finset.univ.filter (· ∈ s i)).card : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ := fun i => by
        rw [PMF.toMeasure_apply_fintype, Finset.sum_indicator_eq_sum_filter]
        simp [PMF.uniformOfFintype_apply, Finset.sum_const, nsmul_eq_mul]
      simp_rw [h1, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hL, hR]
    congr 1
    norm_cast
    have hcard : Finset.univ.filter (fun x : Fin (M + M) → Bool => ∀ i, x i ∈ s i) =
        Fintype.piFinset (fun i => Finset.univ.filter (· ∈ s i)) := by
      ext x; simp [Fintype.mem_piFinset]
    rw [hcard, Fintype.card_piFinset]
  have hpi_rad : Measure.pi (fun j : Fin (M + M) => rademacherMeasure (a j)) =
      (Measure.pi (fun _ : Fin (M + M) => (PMF.uniformOfFintype Bool).toMeasure)).map
        (fun ξ j => a j * (if ξ j then (1 : ℝ) else -1)) := by
    unfold rademacherMeasure
    exact (Measure.pi_map_pi (fun j => (measurable_of_finite _).aemeasurable)).symm
  rw [hpi_rad, Measure.map_map (by fun_prop) (measurable_of_finite _), ← hpi_bool]
  have hmap_e : (meiosisLaw M).map e = (PMF.uniformOfFintype (Fin (M + M) → Bool)).toMeasure := by
    unfold meiosisLaw
    ext s hs
    rw [Measure.map_apply (measurable_of_finite _) hs, PMF.toMeasure_apply_fintype,
      PMF.toMeasure_apply_fintype]
    have hce : Fintype.card (MeiosisSpace M) = Fintype.card (Fin (M + M) → Bool) :=
      Fintype.card_congr e
    refine Fintype.sum_equiv e _ _ fun ω => ?_
    simp [PMF.uniformOfFintype_apply, hce, Set.indicator]
  rw [← hmap_e, Measure.map_map (measurable_of_finite _) (measurable_of_finite _)]
  congr 1
  funext ω
  rw [segregationResidualDip_eq_sum]
  simp only [Function.comp_apply]
  rw [Fin.sum_univ_add, Finset.sum_add_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun k _ => ?_
    have hek : e ω (Fin.castAdd M k) = ω.1 k := by
      change Sum.elim ω.1 ω.2 (finSumFinEquiv.symm (Fin.castAdd M k)) = ω.1 k
      rw [finSumFinEquiv_symm_apply_castAdd]
      rfl
    rw [hek]
    dsimp only [a]
    rw [Fin.append_left]
  · refine Finset.sum_congr rfl fun k _ => ?_
    have hek : e ω (Fin.natAdd M k) = ω.2 k := by
      change Sum.elim ω.1 ω.2 (finSumFinEquiv.symm (Fin.natAdd M k)) = ω.2 k
      rw [finSumFinEquiv_symm_apply_natAdd]
      rfl
    rw [hek]
    dsimp only [a]
    rw [Fin.append_right]

/-- Source: barton_etheridge_veber2017, sec. 2. -/
structure IsC3Bounded {N' : ℕ} (h : (Fin N' → ℝ) → ℝ) (L₃ : ℝ) : Prop where
  measurable : Measurable h
  bounded : ∃ K, ∀ x, |h x| ≤ K
  L₃_nonneg : 0 ≤ L₃
  coord_deriv : ∀ (u : Fin N') (x : Fin N' → ℝ),
    ∃ (g' g'' : ℝ → ℝ),
      (∀ r, HasDerivAt (fun t => h (Function.update x u t)) (g' r) r) ∧
      (∀ r, HasDerivAt g' (g'' r) r) ∧
      (∀ r₁ r₂, |g'' r₁ - g'' r₂| ≤ L₃ * |r₁ - r₂|)

/-- Source: barton_etheridge_veber2017, sec. 2. -/
structure IsC2Bounded {N' : ℕ} (h : (Fin N' → ℝ) → ℝ) (L₂ : ℝ) : Prop where
  measurable : Measurable h
  bounded : ∃ K, ∀ x, |h x| ≤ K
  L₂_nonneg : 0 ≤ L₂
  coord_deriv : ∀ (u : Fin N') (x : Fin N' → ℝ),
    ∃ (g' g'' : ℝ → ℝ),
      (∀ r, HasDerivAt (fun t => h (Function.update x u t)) (g' r) r) ∧
      (∀ r, HasDerivAt g' (g'' r) r) ∧
      (∀ r, |g'' r| ≤ L₂)

private theorem scalar_lindeberg_C3 {M : ℕ} (α : Fin M → ℝ) (P₁ P₂ : DiploidGenotype M)
    {g g' g'' : ℝ → ℝ} {L₃ : ℝ} (hL₃ : 0 ≤ L₃)
    (hg : ∀ x, HasDerivAt g (g' x) x)
    (hg' : ∀ x, HasDerivAt g' (g'' x) x)
    (hlip : ∀ x y, |g'' x - g'' y| ≤ L₃ * |x - y|)
    (hbdd : ∃ K, ∀ x, |g x| ≤ K) :
    |∫ ω, g (traitValue α (offspringGenotype P₁ P₂ ω)) ∂(meiosisLaw M) -
      ∫ r, g r ∂(gaussianReal ((traitValue α P₁ + traitValue α P₂) / 2)
        (condSegVar α P₁ P₂).toNNReal)| ≤
      L₃ / 16 * ∑ k : Fin M, |α k| ^ 3 * (|alleleDiff P₁ k| ^ 3 + |alleleDiff P₂ k| ^ 3) := by
  set m : ℝ := (traitValue α P₁ + traitValue α P₂) / 2
  let a : Fin (M + M) → ℝ := Fin.append
    (fun k => α k * alleleDiff P₁ k / 2) (fun k => α k * alleleDiff P₂ k / 2)
  have hg_cont : Continuous g := continuous_iff_continuousAt.mpr fun z => (hg z).continuousAt
  have hgm_meas : Measurable (fun r : ℝ => g (m + r)) := hg_cont.measurable.comp (by fun_prop)
  have h1 : (∫ ω, g (traitValue α (offspringGenotype P₁ P₂ ω)) ∂(meiosisLaw M)) =
      ∫ z, g (m + ∑ j : Fin (M + M), z j)
        ∂(Measure.pi (fun j : Fin (M + M) => rademacherMeasure (a j))) := by
    have hshift : (fun ω => g (traitValue α (offspringGenotype P₁ P₂ ω))) =
        fun ω => (fun r => g (m + r)) (segregationResidualDip α P₁ P₂ ω) := by
      funext ω; unfold segregationResidualDip; dsimp only [m]; ring_nf
    rw [hshift, ← integral_map (measurable_of_finite _).aemeasurable hgm_meas.aestronglyMeasurable,
      map_meiosisLaw_segResidual_eq_sum_rademacher α P₁ P₂,
      integral_map (by fun_prop) hgm_meas.aestronglyMeasurable]
  have hv_sum : (∑ j : Fin (M + M), (a j ^ 2).toNNReal) = (condSegVar α P₁ P₂).toNNReal := by
    ext
    push_cast
    simp_rw [Real.coe_toNNReal _ (sq_nonneg _)]
    rw [Fin.sum_univ_add]
    have hL : (∑ k : Fin M, a (Fin.castAdd M k) ^ 2) + (∑ k : Fin M, a (Fin.natAdd M k) ^ 2) =
        condSegVar α P₁ P₂ := by
      dsimp only [a, condSegVar]
      simp_rw [Fin.append_left, Fin.append_right]
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [hL, Real.coe_toNNReal]
    unfold condSegVar
    exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun k _ => by positivity)
  have h2 : (∫ r, g r ∂(gaussianReal m (condSegVar α P₁ P₂).toNNReal)) =
      ∫ z, g (m + ∑ j : Fin (M + M), z j)
        ∂(Measure.pi (fun j : Fin (M + M) => gaussianReal 0 (a j ^ 2).toNNReal)) := by
    have hshift_g : gaussianReal m (condSegVar α P₁ P₂).toNNReal =
        (gaussianReal 0 (condSegVar α P₁ P₂).toNNReal).map (fun r => m + r) := by
      rw [gaussianReal_map_const_add, zero_add]
    rw [hshift_g, integral_map (by fun_prop) hg_cont.measurable.aestronglyMeasurable,
      ← hv_sum, ← sum_pi_gaussianReal (fun j => (a j ^ 2).toNNReal)]
    exact integral_map (f := fun r => g (m + r)) (by fun_prop) hgm_meas.aestronglyMeasurable
  rw [h1, h2]
  rcases hbdd with ⟨K, hK⟩
  have hpi := abs_integral_pi_sub_le
    (fun j : Fin (M + M) => rademacherMeasure (a j))
    (fun j : Fin (M + M) => gaussianReal 0 (a j ^ 2).toNNReal)
    (fun z => g (m + ∑ j, z j)) K (hg_cont.measurable.comp (by fun_prop))
    (fun z => hK _) (fun j => L₃ / 2 * |a j| ^ 3) fun j y => by
    have hupd : ∀ r : ℝ, m + ∑ i : Fin (M + M), Function.update y j r i =
        (m + ∑ i ∈ Finset.univ.erase j, y i) + r := fun r => by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j), Function.update_self]
      have hrest : (∑ i ∈ Finset.univ.erase j, Function.update y j r i) =
          ∑ i ∈ Finset.univ.erase j, y i := by
        refine Finset.sum_congr rfl fun i hi =>
          Function.update_of_ne (Finset.ne_of_mem_erase hi) _ _
      rw [hrest]; ring
    simp_rw [hupd]
    exact one_step_lindeberg_bound hL₃ hg hg' hlip ⟨K, hK⟩ _ (a j)
  refine le_trans hpi ?_
  rw [Fin.sum_univ_add]
  dsimp only [a]
  simp_rw [Fin.append_left, Fin.append_right]
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  refine le_of_eq (Finset.sum_congr rfl fun k _ => ?_)
  rw [abs_div, abs_div, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  ring

/-- Source: barton_etheridge_veber2017, Thm 1, sec. 2. -/
theorem quenched_multivariate_lindeberg_C3 {N' M : ℕ} (hM : 1 ≤ M)
    (α : Fin M → ℝ) (P₁ P₂ : Fin N' → DiploidGenotype M)
    {C B L₃ : ℝ} (hC : 0 ≤ C) (_hB : 0 ≤ B)
    (hα : ∀ k, |α k| ≤ C / Real.sqrt M)
    (hδ₁ : ∀ u k, |alleleDiff (P₁ u) k| ≤ B)
    (hδ₂ : ∀ u k, |alleleDiff (P₂ u) k| ≤ B)
    {h : (Fin N' → ℝ) → ℝ} (hh : IsC3Bounded h L₃) :
    |∫ ω, h (multiOffspringTrait α P₁ P₂ ω) ∂(multiMeiosisLaw N' M) -
      ∫ x, h x ∂(multiGaussian (midparentTrait α P₁ P₂)
        (fun u => condSegVar α (P₁ u) (P₂ u)))| ≤
      L₃ * (N' : ℝ) * C ^ 3 * B ^ 3 / (8 * Real.sqrt M) := by
  have hprob : ∀ u : Fin N', IsProbabilityMeasure
      ((meiosisLaw M).map (fun ξ => traitValue α (offspringGenotype (P₁ u) (P₂ u) ξ))) :=
    fun u => ⟨by
      rw [Measure.map_apply (measurable_of_finite _) MeasurableSet.univ, Set.preimage_univ]
      exact measure_univ⟩
  have hmap : (multiMeiosisLaw N' M).map (multiOffspringTrait α P₁ P₂) =
      Measure.pi (fun u : Fin N' =>
        (meiosisLaw M).map (fun ξ => traitValue α (offspringGenotype (P₁ u) (P₂ u) ξ))) := by
    rw [multiMeiosisLaw_eq_pi]
    exact Measure.pi_map_pi (μ := fun _ : Fin N' => meiosisLaw M)
      (f := fun u ξ => traitValue α (offspringGenotype (P₁ u) (P₂ u) ξ))
      (fun u => (measurable_of_finite _).aemeasurable)
  have hL : (∫ ω, h (multiOffspringTrait α P₁ P₂ ω) ∂(multiMeiosisLaw N' M)) =
      ∫ x, h x ∂(Measure.pi (fun u : Fin N' =>
        (meiosisLaw M).map (fun ξ => traitValue α (offspringGenotype (P₁ u) (P₂ u) ξ)))) := by
    rw [← hmap,
      integral_map (measurable_of_finite _).aemeasurable hh.measurable.aestronglyMeasurable]
  rw [hL]
  unfold multiGaussian
  rcases hh.bounded with ⟨K, hK⟩
  have hpi := abs_integral_pi_sub_le
    (fun u => (meiosisLaw M).map (fun ξ => traitValue α (offspringGenotype (P₁ u) (P₂ u) ξ)))
    (fun u => gaussianReal (midparentTrait α P₁ P₂ u) (condSegVar α (P₁ u) (P₂ u)).toNNReal)
    h K hh.measurable hK
    (fun u => L₃ / 16 * ∑ k : Fin M,
      |α k| ^ 3 * (|alleleDiff (P₁ u) k| ^ 3 + |alleleDiff (P₂ u) k| ^ 3)) fun u y => by
    obtain ⟨g', g'', hg, hg', hlip⟩ := hh.coord_deriv u y
    have hmeas_g : Measurable (fun r => h (Function.update y u r)) :=
      hh.measurable.comp (by fun_prop)
    rw [integral_map (measurable_of_finite _).aemeasurable hmeas_g.aestronglyMeasurable]
    exact scalar_lindeberg_C3 α (P₁ u) (P₂ u) hh.L₃_nonneg hg hg' hlip ⟨K, fun r => hK _⟩
  refine le_trans hpi ?_
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsqrt_pos : 0 < Real.sqrt M := Real.sqrt_pos.mpr hMpos
  have hterm : ∀ u : Fin N',
      L₃ / 16 * ∑ k : Fin M,
        |α k| ^ 3 * (|alleleDiff (P₁ u) k| ^ 3 + |alleleDiff (P₂ u) k| ^ 3) ≤
      L₃ * C ^ 3 * B ^ 3 / (8 * Real.sqrt M) := fun u => by
    have hk : ∀ k : Fin M,
        |α k| ^ 3 * (|alleleDiff (P₁ u) k| ^ 3 + |alleleDiff (P₂ u) k| ^ 3) ≤
        (C / Real.sqrt M) ^ 3 * (2 * B ^ 3) := fun k => by
      have ha3 : |α k| ^ 3 ≤ (C / Real.sqrt M) ^ 3 :=
        pow_le_pow_left₀ (abs_nonneg _) (hα k) 3
      have hd1 : |alleleDiff (P₁ u) k| ^ 3 ≤ B ^ 3 :=
        pow_le_pow_left₀ (abs_nonneg _) (hδ₁ u k) 3
      have hd2 : |alleleDiff (P₂ u) k| ^ 3 ≤ B ^ 3 :=
        pow_le_pow_left₀ (abs_nonneg _) (hδ₂ u k) 3
      exact mul_le_mul ha3 (by linarith) (by positivity) (by positivity)
    have hsum : (∑ k : Fin M,
        |α k| ^ 3 * (|alleleDiff (P₁ u) k| ^ 3 + |alleleDiff (P₂ u) k| ^ 3)) ≤
        (M : ℝ) * ((C / Real.sqrt M) ^ 3 * (2 * B ^ 3)) := by
      calc
        (∑ k : Fin M, |α k| ^ 3 * (|alleleDiff (P₁ u) k| ^ 3 + |alleleDiff (P₂ u) k| ^ 3))
          ≤ ∑ _k : Fin M, (C / Real.sqrt M) ^ 3 * (2 * B ^ 3) :=
            Finset.sum_le_sum fun k _ => hk k
        _ = (M : ℝ) * ((C / Real.sqrt M) ^ 3 * (2 * B ^ 3)) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hL3 := hh.L₃_nonneg
    calc
      L₃ / 16 * ∑ k : Fin M,
          |α k| ^ 3 * (|alleleDiff (P₁ u) k| ^ 3 + |alleleDiff (P₂ u) k| ^ 3)
        ≤ L₃ / 16 * ((M : ℝ) * ((C / Real.sqrt M) ^ 3 * (2 * B ^ 3))) :=
          mul_le_mul_of_nonneg_left hsum (by linarith)
      _ = L₃ * C ^ 3 * B ^ 3 / (8 * Real.sqrt M) := by
          have hsq : Real.sqrt M ^ 2 = (M : ℝ) := Real.sq_sqrt (le_of_lt hMpos)
          have hcube : Real.sqrt M ^ 3 = (M : ℝ) * Real.sqrt M := by
            rw [pow_succ, hsq]
          rw [div_pow, hcube]
          field_simp [ne_of_gt hMpos, ne_of_gt hsqrt_pos]
          ring
  calc
    (∑ u : Fin N', L₃ / 16 * ∑ k : Fin M,
        |α k| ^ 3 * (|alleleDiff (P₁ u) k| ^ 3 + |alleleDiff (P₂ u) k| ^ 3))
      ≤ ∑ _u : Fin N', L₃ * C ^ 3 * B ^ 3 / (8 * Real.sqrt M) :=
        Finset.sum_le_sum fun u _ => hterm u
    _ = L₃ * (N' : ℝ) * C ^ 3 * B ^ 3 / (8 * Real.sqrt M) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

private theorem scalar_gaussian_var_comparison_C2 {g g' g'' : ℝ → ℝ} {L₂ : ℝ} (hL₂ : 0 ≤ L₂)
    (hg : ∀ x, HasDerivAt g (g' x) x)
    (hg' : ∀ x, HasDerivAt g' (g'' x) x)
    (hbdd2 : ∀ x, |g'' x| ≤ L₂)
    (hbdd : ∃ K, ∀ x, |g x| ≤ K)
    {m v₁ v₂ : ℝ} (hv₁ : 0 ≤ v₁) (hv₂ : 0 ≤ v₂) :
    |∫ r, g r ∂(gaussianReal m v₁.toNNReal) - ∫ r, g r ∂(gaussianReal m v₂.toNNReal)| ≤
      L₂ / 2 * |v₁ - v₂| := by
  suffices hle : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b →
      |∫ r, g r ∂(gaussianReal m b.toNNReal) - ∫ r, g r ∂(gaussianReal m a.toNNReal)| ≤
        L₂ / 2 * (b - a) by
    rcases le_total v₁ v₂ with h12 | h21
    · rw [abs_sub_comm, abs_of_nonpos (sub_nonpos.mpr h12)]
      simpa using hle hv₁ h12
    · rw [abs_of_nonneg (sub_nonneg.mpr h21)]
      exact hle hv₂ h21
  intro a b ha hab
  rcases hbdd with ⟨K, hK⟩
  have hg_cont : Continuous g := continuous_iff_continuousAt.mpr fun z => (hg z).continuousAt
  set d : ℝ≥0 := (b - a).toNNReal
  have hd_coe : (d : ℝ) = b - a := Real.coe_toNNReal _ (sub_nonneg.mpr hab)
  have hsum_v : a.toNNReal + d = b.toNNReal := by
    ext
    simp [Real.coe_toNNReal _ ha, Real.coe_toNNReal _ (le_trans ha hab), hd_coe]
  have hconv : gaussianReal m b.toNNReal =
      ((gaussianReal m a.toNNReal).prod (gaussianReal 0 d)).map (fun p : ℝ × ℝ => p.1 + p.2) := by
    have h := gaussianReal_conv_gaussianReal (m₁ := m) (m₂ := 0) (v₁ := a.toNNReal) (v₂ := d)
    rw [add_zero, hsum_v, Measure.conv] at h
    exact h.symm
  rw [hconv, integral_map (by fun_prop) hg_cont.measurable.aestronglyMeasurable]
  have hint_prod : Integrable (fun p : ℝ × ℝ => g (p.1 + p.2))
      ((gaussianReal m a.toNNReal).prod (gaussianReal 0 d)) :=
    Integrable.of_bound (hg_cont.measurable.comp (by fun_prop)).aestronglyMeasurable K
      (Filter.Eventually.of_forall fun _ => by rw [Real.norm_eq_abs]; exact hK _)
  rw [MeasureTheory.integral_prod _ hint_prod]
  have hint_x : Integrable (fun x => g x) (gaussianReal m a.toNNReal) :=
    Integrable.of_bound hg_cont.measurable.aestronglyMeasurable K
      (Filter.Eventually.of_forall fun _ => by rw [Real.norm_eq_abs]; exact hK _)
  rw [← integral_sub hint_prod.integral_prod_left hint_x]
  refine le_trans abs_integral_le_integral_abs ?_
  have hpt : ∀ x : ℝ, |∫ y, g (x + y) ∂(gaussianReal 0 d) - g x| ≤ L₂ / 2 * (b - a) := fun x => by
    have h1 : Integrable (fun y => g (x + y)) (gaussianReal 0 d) :=
      Integrable.of_bound (hg_cont.measurable.comp (by fun_prop)).aestronglyMeasurable K
        (Filter.Eventually.of_forall fun _ => by rw [Real.norm_eq_abs]; exact hK _)
    have h2 : Integrable (fun y : ℝ => g x + g' x * y) (gaussianReal 0 d) :=
      (integrable_const _).add
        (((memLp_id_gaussianReal (μ := 0) (v := d) 1).integrable le_rfl).const_mul _)
    have hlin : (∫ y, (g x + g' x * y) ∂(gaussianReal 0 d)) = g x := by
      have hc : Integrable (fun _ : ℝ => g x) (gaussianReal 0 d) := integrable_const _
      have hl : Integrable (fun y : ℝ => g' x * y) (gaussianReal 0 d) :=
        ((memLp_id_gaussianReal (μ := 0) (v := d) 1).integrable le_rfl).const_mul _
      rw [integral_add hc hl, integral_const, probReal_univ, one_smul, integral_const_mul,
        show (∫ y, y ∂(gaussianReal 0 d)) = 0 from integral_id_gaussianReal]
      ring
    rw [← hlin, ← integral_sub h1 h2]
    refine le_trans abs_integral_le_integral_abs ?_
    have hsq_int : Integrable (fun y : ℝ => L₂ / 2 * y ^ 2) (gaussianReal 0 d) := by
      have h := (memLp_id_gaussianReal (μ := 0) (v := d) 2).integrable_norm_pow (by norm_num)
      exact (h.congr (Filter.Eventually.of_forall fun r => by simp [sq_abs])).const_mul _
    have hmono := integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => abs_nonneg _)
      hsq_int (Filter.Eventually.of_forall fun y => by
        have h := taylor_order_two_bound hL₂ hg hg' hbdd2 x y
        simpa [sub_sub] using h)
    rw [integral_const_mul, integral_sq_gaussianReal, hd_coe] at hmono
    exact hmono
  have hmono := integral_mono_of_nonneg (μ := gaussianReal m a.toNNReal)
    (Filter.Eventually.of_forall fun _ => abs_nonneg _)
    (integrable_const _) (Filter.Eventually.of_forall hpt)
  simpa using hmono

/-- Source: barton_etheridge_veber2017, Thm 1. -/
theorem multiGaussian_var_comparison_C2 {N' : ℕ} (m v₁ v₂ : Fin N' → ℝ)
    (hv₁ : ∀ u, 0 ≤ v₁ u) (hv₂ : ∀ u, 0 ≤ v₂ u)
    {h : (Fin N' → ℝ) → ℝ} {L₂ : ℝ} (hh : IsC2Bounded h L₂) :
    |∫ x, h x ∂(multiGaussian m v₁) - ∫ x, h x ∂(multiGaussian m v₂)| ≤
      L₂ / 2 * ∑ u : Fin N', |v₁ u - v₂ u| := by
  unfold multiGaussian
  rcases hh.bounded with ⟨K, hK⟩
  have hpi := abs_integral_pi_sub_le
    (fun u => gaussianReal (m u) (v₁ u).toNNReal)
    (fun u => gaussianReal (m u) (v₂ u).toNNReal)
    h K hh.measurable hK (fun u => L₂ / 2 * |v₁ u - v₂ u|) fun u y => by
    obtain ⟨g', g'', hg, hg', hbdd2⟩ := hh.coord_deriv u y
    exact scalar_gaussian_var_comparison_C2 hh.L₂_nonneg hg hg' hbdd2
      ⟨K, fun r => hK _⟩ (hv₁ u) (hv₂ u)
  rw [Finset.mul_sum]
  exact hpi

/-- Source: barton_etheridge_veber2017, sec. 2. -/
noncomputable def gaussSmooth {N' : ℕ} (δ : ℝ) (f : (Fin N' → ℝ) → ℝ) (x : Fin N' → ℝ) : ℝ :=
  ∫ z, f (fun u => x u + δ * z u) ∂(Measure.pi (fun _ : Fin N' => gaussianReal 0 1))

/-- Source: barton_etheridge_veber2017, sec. 2. -/
theorem gaussSmooth_approx {N' : ℕ} {δ L : ℝ} (hδ : 0 < δ) (hL : 0 ≤ L)
    {f : (Fin N' → ℝ) → ℝ} (hf_meas : Measurable f)
    (hf_lip : ∀ x y, |f x - f y| ≤ L * ∑ u : Fin N', |x u - y u|) (x : Fin N' → ℝ) :
    |gaussSmooth δ f x - f x| ≤ L * (N' : ℝ) * δ := by
  unfold gaussSmooth
  set μ : Measure (Fin N' → ℝ) := Measure.pi (fun _ : Fin N' => gaussianReal 0 1)
  have hdom : Integrable (fun z : Fin N' → ℝ => L * δ * ∑ u : Fin N', |z u|) μ := by
    have hsum : Integrable (fun z : Fin N' → ℝ => ∑ u : Fin N', |z u|) μ := by
      refine integrable_finsetSum Finset.univ fun u _ => ?_
      have hu : Integrable (fun r : ℝ => |r|) (gaussianReal 0 1) :=
        ((memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable le_rfl).norm
      exact integrable_comp_eval hu
    exact hsum.const_mul (L * δ)
  have hf_int : Integrable (fun z : Fin N' → ℝ => f (fun u => x u + δ * z u)) μ := by
    have hshift : Measurable (fun z : Fin N' → ℝ => fun u => x u + δ * z u) :=
      measurable_pi_iff.mpr fun u =>
        measurable_const.add (measurable_const.mul (measurable_pi_apply u))
    refine Integrable.mono' (hdom.add (integrable_const |f x|))
      (hf_meas.comp hshift).aestronglyMeasurable (Filter.Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs]
    have h1 := hf_lip (fun u => x u + δ * z u) x
    have h2 : (∑ u : Fin N', |x u + δ * z u - x u|) = δ * ∑ u : Fin N', |z u| := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [add_sub_cancel_left, abs_mul, abs_of_pos hδ]
    rw [h2] at h1
    have htri : |f (fun u => x u + δ * z u)| ≤ |f (fun u => x u + δ * z u) - f x| + |f x| := by
      simpa using abs_add_le (f (fun u => x u + δ * z u) - f x) (f x)
    have hLmul : L * (δ * ∑ u : Fin N', |z u|) = L * δ * ∑ u : Fin N', |z u| := by ring
    dsimp only [Pi.add_apply]
    linarith
  have hconst : (∫ _ : Fin N' → ℝ, f x ∂μ) = f x := by
    rw [integral_const, probReal_univ, one_smul]
  rw [← hconst, ← integral_sub hf_int (integrable_const (f x))]
  refine le_trans abs_integral_le_integral_abs ?_
  have hmono := integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => abs_nonneg _)
    hdom (Filter.Eventually.of_forall fun z => by
      have h1 := hf_lip (fun u => x u + δ * z u) x
      have h2 : (∑ u : Fin N', |x u + δ * z u - x u|) = δ * ∑ u : Fin N', |z u| := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [add_sub_cancel_left, abs_mul, abs_of_pos hδ]
      rw [h2] at h1
      have hLmul : L * (δ * ∑ u : Fin N', |z u|) = L * δ * ∑ u : Fin N', |z u| := by ring
      linarith)
  refine le_trans hmono ?_
  rw [integral_const_mul, integral_finsetSum _ fun u _ =>
    integrable_comp_eval ((memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable le_rfl).norm]
  have hsum_le : (∑ u : Fin N', ∫ z : Fin N' → ℝ, |z u| ∂μ) ≤ (N' : ℝ) := by
    have hterm : ∀ u : Fin N', (∫ z : Fin N' → ℝ, |z u| ∂μ) ≤ 1 := fun u => by
      have hmp := measurePreserving_eval (fun _ : Fin N' => gaussianReal 0 1) u
      have heq : (∫ z : Fin N' → ℝ, |z u| ∂μ) = ∫ r, |r| ∂(gaussianReal 0 1) := by
        rw [← hmp.map_eq, integral_map (measurable_pi_apply u).aemeasurable (by fun_prop)]
      rw [heq]
      exact integral_abs_gaussianReal_std_le_one
    calc
      (∑ u : Fin N', ∫ z : Fin N' → ℝ, |z u| ∂μ)
        ≤ ∑ _u : Fin N', (1 : ℝ) := Finset.sum_le_sum fun u _ => hterm u
      _ = (N' : ℝ) := by simp
  have hLd : 0 ≤ L * δ := mul_nonneg hL (le_of_lt hδ)
  nlinarith

/-- Source: barton_etheridge_veber2017, Thm 1. -/
theorem multiGaussian_var_comparison_lipschitz {N' : ℕ} (m v₁ v₂ : Fin N' → ℝ)
    (hv₁ : ∀ u, 0 ≤ v₁ u) (hv₂ : ∀ u, 0 < v₂ u)
    {f : (Fin N' → ℝ) → ℝ} {L : ℝ} (hL : 0 ≤ L) (hf_meas : Measurable f)
    (hf_lip : ∀ x y, |f x - f y| ≤ L * ∑ u : Fin N', |x u - y u|) :
    |∫ x, f x ∂(multiGaussian m v₁) - ∫ x, f x ∂(multiGaussian m v₂)| ≤
      L * ∑ u : Fin N', |v₁ u - v₂ u| / Real.sqrt (v₂ u) := by
  unfold multiGaussian
  set μ₀ : Measure (Fin N' → ℝ) := Measure.pi (fun _ : Fin N' => gaussianReal 0 1)
  have hscale : ∀ v : Fin N' → ℝ, (∀ u, 0 ≤ v u) →
      Measure.pi (fun u => gaussianReal (m u) (v u).toNNReal) =
        μ₀.map (fun z u => m u + Real.sqrt (v u) * z u) := fun v hv => by
    have hcoord : ∀ u : Fin N', gaussianReal (m u) (v u).toNNReal =
        (gaussianReal 0 1).map (fun r => m u + Real.sqrt (v u) * r) := fun u => by
      have h1 : (gaussianReal 0 1).map (fun r => Real.sqrt (v u) * r) =
          gaussianReal 0 (v u).toNNReal := by
        rw [gaussianReal_map_const_mul]
        congr 1
        · ring
        · ext
          simp [Real.sq_sqrt (hv u), Real.coe_toNNReal _ (hv u)]
      have h2 : ((gaussianReal 0 1).map (fun r => Real.sqrt (v u) * r)).map (fun r => m u + r) =
          gaussianReal (m u) (v u).toNNReal := by
        rw [h1, gaussianReal_map_const_add, zero_add]
      rw [← h2, Measure.map_map (by fun_prop) (by fun_prop)]
      rfl
    simp_rw [hcoord]
    exact (Measure.pi_map_pi (f := fun u r => m u + Real.sqrt (v u) * r)
      (fun u => by fun_prop)).symm
  rw [hscale v₁ hv₁, hscale v₂ (fun u => le_of_lt (hv₂ u))]
  have hmeas1 : Measurable (fun z : Fin N' → ℝ => fun u => m u + Real.sqrt (v₁ u) * z u) :=
    measurable_pi_iff.mpr fun u =>
      measurable_const.add (measurable_const.mul (measurable_pi_apply u))
  have hmeas2 : Measurable (fun z : Fin N' → ℝ => fun u => m u + Real.sqrt (v₂ u) * z u) :=
    measurable_pi_iff.mpr fun u =>
      measurable_const.add (measurable_const.mul (measurable_pi_apply u))
  rw [integral_map hmeas1.aemeasurable hf_meas.aestronglyMeasurable,
    integral_map hmeas2.aemeasurable hf_meas.aestronglyMeasurable]
  have hint_fn : ∀ (v : Fin N' → ℝ),
      Integrable (fun z : Fin N' → ℝ => f (fun u => m u + Real.sqrt (v u) * z u)) μ₀ := fun v => by
    have hdom : Integrable (fun z : Fin N' → ℝ =>
        L * (∑ u : Fin N', Real.sqrt (v u) * |z u|) + |f m|) μ₀ := by
      have hs : Integrable (fun z : Fin N' → ℝ => ∑ u : Fin N', Real.sqrt (v u) * |z u|) μ₀ :=
        integrable_finsetSum Finset.univ fun u _ =>
          (integrable_comp_eval
            ((memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable le_rfl).norm).const_mul _
      exact (hs.const_mul L).add (integrable_const _)
    have hm : Measurable (fun z : Fin N' → ℝ => fun u => m u + Real.sqrt (v u) * z u) :=
      measurable_pi_iff.mpr fun u =>
        measurable_const.add (measurable_const.mul (measurable_pi_apply u))
    refine Integrable.mono' hdom (hf_meas.comp hm).aestronglyMeasurable
      (Filter.Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs]
    have h1 := hf_lip (fun u => m u + Real.sqrt (v u) * z u) m
    have h2 : (∑ u : Fin N', |m u + Real.sqrt (v u) * z u - m u|) =
        ∑ u : Fin N', Real.sqrt (v u) * |z u| := by
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [add_sub_cancel_left, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    rw [h2] at h1
    have htri : |f (fun u => m u + Real.sqrt (v u) * z u)| ≤
        |f (fun u => m u + Real.sqrt (v u) * z u) - f m| + |f m| := by
      simpa using abs_add_le (f (fun u => m u + Real.sqrt (v u) * z u) - f m) (f m)
    linarith
  rw [← integral_sub (hint_fn v₁) (hint_fn v₂)]
  refine le_trans abs_integral_le_integral_abs ?_
  have hdom_diff : Integrable (fun z : Fin N' → ℝ =>
      L * ∑ u : Fin N', |Real.sqrt (v₁ u) - Real.sqrt (v₂ u)| * |z u|) μ₀ := by
    have hs : Integrable (fun z : Fin N' → ℝ =>
        ∑ u : Fin N', |Real.sqrt (v₁ u) - Real.sqrt (v₂ u)| * |z u|) μ₀ :=
      integrable_finsetSum Finset.univ fun u _ =>
        (integrable_comp_eval
          ((memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable le_rfl).norm).const_mul _
    exact hs.const_mul L
  have hmono := integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => abs_nonneg _)
    hdom_diff (Filter.Eventually.of_forall fun z => by
      have h1 := hf_lip (fun u => m u + Real.sqrt (v₁ u) * z u)
        (fun u => m u + Real.sqrt (v₂ u) * z u)
      have h2 : (∑ u : Fin N', |(m u + Real.sqrt (v₁ u) * z u) - (m u + Real.sqrt (v₂ u) * z u)|) =
          ∑ u : Fin N', |Real.sqrt (v₁ u) - Real.sqrt (v₂ u)| * |z u| := by
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [show (m u + Real.sqrt (v₁ u) * z u) - (m u + Real.sqrt (v₂ u) * z u) =
            (Real.sqrt (v₁ u) - Real.sqrt (v₂ u)) * z u by ring, abs_mul]
      rwa [h2] at h1)
  refine le_trans hmono ?_
  rw [integral_const_mul, integral_finsetSum _ fun u _ =>
    (integrable_comp_eval
      ((memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable le_rfl).norm).const_mul _]
  refine mul_le_mul_of_nonneg_left ?_ hL
  refine Finset.sum_le_sum fun u _ => ?_
  rw [integral_const_mul]
  have hmp := measurePreserving_eval (fun _ : Fin N' => gaussianReal 0 1) u
  have heq : (∫ z : Fin N' → ℝ, |z u| ∂μ₀) = ∫ r, |r| ∂(gaussianReal 0 1) := by
    rw [← hmp.map_eq, integral_map (measurable_pi_apply u).aemeasurable (by fun_prop)]
  rw [heq]
  have h1 : |Real.sqrt (v₁ u) - Real.sqrt (v₂ u)| * ∫ r, |r| ∂(gaussianReal 0 1) ≤
      |Real.sqrt (v₁ u) - Real.sqrt (v₂ u)| := by
    have := integral_abs_gaussianReal_std_le_one
    nlinarith [abs_nonneg (Real.sqrt (v₁ u) - Real.sqrt (v₂ u))]
  refine le_trans h1 ?_
  have hpos2 : 0 < Real.sqrt (v₂ u) := Real.sqrt_pos.mpr (hv₂ u)
  have hsum_pos : 0 < Real.sqrt (v₁ u) + Real.sqrt (v₂ u) :=
    add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) hpos2
  have hdiff : |v₁ u - v₂ u| =
      |Real.sqrt (v₁ u) - Real.sqrt (v₂ u)| * (Real.sqrt (v₁ u) + Real.sqrt (v₂ u)) := by
    have hsq1 : Real.sqrt (v₁ u) ^ 2 = v₁ u := Real.sq_sqrt (hv₁ u)
    have hsq2 : Real.sqrt (v₂ u) ^ 2 = v₂ u := Real.sq_sqrt (le_of_lt (hv₂ u))
    rw [show v₁ u - v₂ u = (Real.sqrt (v₁ u) - Real.sqrt (v₂ u)) *
        (Real.sqrt (v₁ u) + Real.sqrt (v₂ u)) by nlinarith, abs_mul, abs_of_pos hsum_pos]
  rw [le_div_iff₀ hpos2, hdiff]
  nlinarith [abs_nonneg (Real.sqrt (v₁ u) - Real.sqrt (v₂ u)), Real.sqrt_nonneg (v₁ u)]

end LindebergAndWasserstein

section SelectionTiltAndConcentration

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Source: barton_etheridge_veber2017, sec. 3. -/
noncomputable def selectionTilt (μ : Measure Ω) (w : Ω → ℝ) : Measure Ω :=
  μ.withDensity (fun ω => ENNReal.ofReal (w ω / ∫ ω', w ω' ∂μ))

/-- Source: barton_etheridge_veber2017, sec. 3. -/
theorem selectionTilt_isProbabilityMeasure {μ : Measure Ω} {w : Ω → ℝ}
    (hw_nn : ∀ᵐ ω ∂μ, 0 ≤ w ω)
    (hw_int : Integrable w μ) (hw_pos : 0 < ∫ ω, w ω ∂μ) :
    IsProbabilityMeasure (selectionTilt μ w) := by
  constructor
  unfold selectionTilt
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hdiv_int : Integrable (fun ω => w ω / ∫ ω', w ω' ∂μ) μ := hw_int.div_const _
  have hdiv_nn : ∀ᵐ ω ∂μ, 0 ≤ w ω / ∫ ω', w ω' ∂μ := by
    filter_upwards [hw_nn] with ω hω
    exact div_nonneg hω (le_of_lt hw_pos)
  rw [← ofReal_integral_eq_lintegral_ofReal hdiv_int hdiv_nn,
    integral_div, div_self (ne_of_gt hw_pos), ENNReal.ofReal_one]

/-- Source: barton_etheridge_veber2017, sec. 3. -/
theorem integral_selectionTilt {μ : Measure Ω} {w f : Ω → ℝ}
    (hw_meas : AEMeasurable w μ) (hw_nn : ∀ᵐ ω ∂μ, 0 ≤ w ω) (hw_pos : 0 < ∫ ω, w ω ∂μ) :
    (∫ ω, f ω ∂(selectionTilt μ w)) = (∫ ω, w ω * f ω ∂μ) / (∫ ω, w ω ∂μ) := by
  unfold selectionTilt
  have hmeas_d : AEMeasurable (fun ω => ENNReal.ofReal (w ω / ∫ ω', w ω' ∂μ)) μ :=
    ENNReal.measurable_ofReal.comp_aemeasurable (hw_meas.div_const _)
  have hlt : ∀ᵐ ω ∂μ, ENNReal.ofReal (w ω / ∫ ω', w ω' ∂μ) < ∞ :=
    Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  rw [integral_withDensity_eq_integral_toReal_smul₀ hmeas_d hlt]
  have hcongr : (fun ω => (ENNReal.ofReal (w ω / ∫ ω', w ω' ∂μ)).toReal • f ω) =ᵐ[μ]
      fun ω => (∫ ω', w ω' ∂μ)⁻¹ * (w ω * f ω) := by
    filter_upwards [hw_nn] with ω hω
    rw [smul_eq_mul, ENNReal.toReal_ofReal (div_nonneg hω (le_of_lt hw_pos))]
    ring
  rw [integral_congr_ae hcongr, integral_const_mul, div_eq_inv_mul]

/-- Source: barton_etheridge_veber2017, sec. 3. -/
theorem selectionTilt_comp {μ : Measure Ω} {w₁ w₂ : Ω → ℝ}
    (hw₁_meas : AEMeasurable w₁ μ) (hw₂_meas : AEMeasurable w₂ μ)
    (hw₁_nn : ∀ᵐ ω ∂μ, 0 ≤ w₁ ω) (hw₂_nn : ∀ᵐ ω ∂μ, 0 ≤ w₂ ω)
    (hw₁_pos : 0 < ∫ ω, w₁ ω ∂μ) (hw₁₂_pos : 0 < ∫ ω, w₁ ω * w₂ ω ∂μ) :
    selectionTilt (selectionTilt μ w₁) w₂ = selectionTilt μ (fun ω => w₁ ω * w₂ ω) := by
  unfold selectionTilt
  have hmeas1 : AEMeasurable (fun ω => ENNReal.ofReal (w₁ ω / ∫ ω', w₁ ω' ∂μ)) μ :=
    ENNReal.measurable_ofReal.comp_aemeasurable (hw₁_meas.div_const _)
  have hZ₂ : (∫ ω', w₂ ω' ∂(μ.withDensity (fun ω => ENNReal.ofReal (w₁ ω / ∫ ω'', w₁ ω'' ∂μ)))) =
      (∫ ω', w₁ ω' * w₂ ω' ∂μ) / (∫ ω', w₁ ω' ∂μ) :=
    integral_selectionTilt hw₁_meas hw₁_nn hw₁_pos
  have hmeas2 : AEMeasurable (fun ω => ENNReal.ofReal (w₂ ω /
      ((∫ ω', w₁ ω' * w₂ ω' ∂μ) / (∫ ω', w₁ ω' ∂μ)))) μ :=
    ENNReal.measurable_ofReal.comp_aemeasurable (hw₂_meas.div_const _)
  rw [hZ₂]
  ext s hs
  rw [withDensity_apply _ hs, withDensity_apply _ hs, restrict_withDensity hs,
    lintegral_withDensity_eq_lintegral_mul₀ hmeas1.restrict hmeas2.restrict]
  refine setLIntegral_congr_fun_ae hs ?_
  filter_upwards [hw₁_nn, hw₂_nn] with ω h1 h2 _
  have hZ2pos : 0 < (∫ ω', w₁ ω' * w₂ ω' ∂μ) / (∫ ω', w₁ ω' ∂μ) := div_pos hw₁₂_pos hw₁_pos
  dsimp only [Pi.mul_apply]
  rw [← ENNReal.ofReal_mul (div_nonneg h1 (le_of_lt hw₁_pos))]
  congr 1
  field_simp [ne_of_gt hw₁_pos, ne_of_gt hw₁₂_pos]

/-- Source: barton_etheridge_veber2017, sec. 3. -/
theorem neutral_condSegVar_L2_concentration {M : ℕ} (hM : 1 ≤ M)
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (α : Fin M → ℝ) (G₁ G₂ : Ω → DiploidGenotype M)
    {C B V_seg : ℝ} (_hC : 0 ≤ C) (_hB : 0 ≤ B)
    (hα : ∀ k, |α k| ≤ C / Real.sqrt M)
    (hδ₁ : ∀ ω k, |alleleDiff (G₁ ω) k| ≤ B)
    (hδ₂ : ∀ ω k, |alleleDiff (G₂ ω) k| ≤ B)
    (hmeas : ∀ k, AEStronglyMeasurable
      (fun ω => alleleDiff (G₁ ω) k ^ 2 + alleleDiff (G₂ ω) k ^ 2) μ)
    (hmean : (1 / 4 : ℝ) * ∑ k : Fin M,
      α k ^ 2 * (∫ ω, (alleleDiff (G₁ ω) k ^ 2 + alleleDiff (G₂ ω) k ^ 2) ∂μ) = V_seg)
    (huncorr : ∀ k l : Fin M, k ≠ l →
      (∫ ω,
        ((alleleDiff (G₁ ω) k ^ 2 + alleleDiff (G₂ ω) k ^ 2) -
          ∫ ω', (alleleDiff (G₁ ω') k ^ 2 + alleleDiff (G₂ ω') k ^ 2) ∂μ) *
        ((alleleDiff (G₁ ω) l ^ 2 + alleleDiff (G₂ ω) l ^ 2) -
          ∫ ω', (alleleDiff (G₁ ω') l ^ 2 + alleleDiff (G₂ ω') l ^ 2) ∂μ) ∂μ) = 0) :
    (∫ ω, (condSegVar α (G₁ ω) (G₂ ω) - V_seg) ^ 2 ∂μ) ≤
      C ^ 4 * B ^ 4 / (4 * (M : ℝ)) := by
  let D : Fin M → Ω → ℝ := fun k ω => alleleDiff (G₁ ω) k ^ 2 + alleleDiff (G₂ ω) k ^ 2
  let mD : Fin M → ℝ := fun k => ∫ ω, D k ω ∂μ
  let X : Fin M → Ω → ℝ := fun k ω => α k ^ 2 * (D k ω - mD k)
  have hD_bdd : ∀ k ω, 0 ≤ D k ω ∧ D k ω ≤ 2 * B ^ 2 := fun k ω => by
    dsimp only [D]
    have h1 : alleleDiff (G₁ ω) k ^ 2 ≤ B ^ 2 := by
      have := pow_le_pow_left₀ (abs_nonneg _) (hδ₁ ω k) 2
      rwa [sq_abs] at this
    have h2 : alleleDiff (G₂ ω) k ^ 2 ≤ B ^ 2 := by
      have := pow_le_pow_left₀ (abs_nonneg _) (hδ₂ ω k) 2
      rwa [sq_abs] at this
    exact ⟨by positivity, by linarith⟩
  have hD_int : ∀ k, Integrable (D k) μ := fun k =>
    Integrable.of_bound (hmeas k) (2 * B ^ 2)
      (Filter.Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hD_bdd k ω).1]
        exact (hD_bdd k ω).2)
  have hmD_bdd : ∀ k, 0 ≤ mD k ∧ mD k ≤ 2 * B ^ 2 := fun k => by
    constructor
    · exact integral_nonneg fun ω => (hD_bdd k ω).1
    · have h := integral_mono_of_nonneg (μ := μ)
        (Filter.Eventually.of_forall fun ω => (hD_bdd k ω).1)
        (integrable_const (2 * B ^ 2)) (Filter.Eventually.of_forall fun ω => (hD_bdd k ω).2)
      simpa [mD] using h
  have hX_bdd : ∀ k ω, |X k ω| ≤ α k ^ 2 * (2 * B ^ 2) := fun k ω => by
    dsimp only [X]
    rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    rw [abs_le]
    constructor <;> linarith [(hD_bdd k ω).1, (hD_bdd k ω).2, (hmD_bdd k).1, (hmD_bdd k).2]
  have hX_meas : ∀ k, AEStronglyMeasurable (X k) μ := fun k =>
    ((hmeas k).sub aestronglyMeasurable_const).const_mul (α k ^ 2)
  have hX_prod_int : ∀ k l, Integrable (fun ω => X k ω * X l ω) μ := fun k l =>
    Integrable.of_bound ((hX_meas k).mul (hX_meas l))
      ((α k ^ 2 * (2 * B ^ 2)) * (α l ^ 2 * (2 * B ^ 2)))
      (Filter.Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hX_bdd k ω) (hX_bdd l ω) (abs_nonneg _) (by positivity))
  have hdiff : ∀ ω, condSegVar α (G₁ ω) (G₂ ω) - V_seg = (1 / 4 : ℝ) * ∑ k : Fin M, X k ω := by
    intro ω
    unfold condSegVar
    rw [← hmean, ← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun k _ => by dsimp only [X, D, mD]; ring
  have hsq : ∀ ω, (condSegVar α (G₁ ω) (G₂ ω) - V_seg) ^ 2 =
      (1 / 16 : ℝ) * ∑ k : Fin M, ∑ l : Fin M, X k ω * X l ω := fun ω => by
    rw [hdiff ω, mul_pow, sq (∑ k : Fin M, X k ω), Finset.sum_mul]
    congr 1
    · norm_num
    · refine Finset.sum_congr rfl fun k _ => Finset.mul_sum _ _ _
  simp_rw [hsq]
  rw [integral_const_mul, integral_finsetSum Finset.univ fun k _ =>
    integrable_finsetSum Finset.univ fun l _ => hX_prod_int k l]
  have hinner : ∀ k : Fin M,
      (∫ ω, ∑ l : Fin M, X k ω * X l ω ∂μ) = ∫ ω, X k ω ^ 2 ∂μ := fun k => by
    rw [integral_finsetSum Finset.univ fun l _ => hX_prod_int k l]
    have hterm : ∀ l : Fin M, (∫ ω, X k ω * X l ω ∂μ) =
        if l = k then ∫ ω, X k ω ^ 2 ∂μ else 0 := fun l => by
      by_cases hlk : l = k
      · subst hlk; simp [sq]
      · simp only [hlk, ite_false]
        have hfac : (fun ω => X k ω * X l ω) =
            fun ω => (α k ^ 2 * α l ^ 2) * ((D k ω - mD k) * (D l ω - mD l)) := by
          funext ω; dsimp only [X]; ring
        rw [hfac, integral_const_mul, huncorr k l (Ne.symm hlk), mul_zero]
    simp_rw [hterm]
    simp
  simp_rw [hinner]
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hvar_le : ∀ k : Fin M, (∫ ω, X k ω ^ 2 ∂μ) ≤ 4 * C ^ 4 * B ^ 4 / (M : ℝ) ^ 2 := fun k => by
    have hpt : ∀ ω, X k ω ^ 2 ≤ 4 * C ^ 4 * B ^ 4 / (M : ℝ) ^ 2 := fun ω => by
      have ha4 : α k ^ 4 ≤ C ^ 4 / (M : ℝ) ^ 2 := by
        have h1 := pow_le_pow_left₀ (abs_nonneg _) (hα k) 4
        have h2 : |α k| ^ 4 = α k ^ 4 := by
          rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]
        have h3 : (C / Real.sqrt M) ^ 4 = C ^ 4 / (M : ℝ) ^ 2 := by
          rw [div_pow, show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul,
            Real.sq_sqrt (le_of_lt hMpos)]
        linarith
      have hx2 : X k ω ^ 2 ≤ (α k ^ 2 * (2 * B ^ 2)) ^ 2 := by
        have := pow_le_pow_left₀ (abs_nonneg _) (hX_bdd k ω) 2
        rwa [sq_abs] at this
      have hexp : (α k ^ 2 * (2 * B ^ 2)) ^ 2 = α k ^ 4 * (4 * B ^ 4) := by ring
      rw [hexp] at hx2
      have hmul : α k ^ 4 * (4 * B ^ 4) ≤ C ^ 4 / (M : ℝ) ^ 2 * (4 * B ^ 4) :=
        mul_le_mul_of_nonneg_right ha4 (by positivity)
      have heq : C ^ 4 / (M : ℝ) ^ 2 * (4 * B ^ 4) = 4 * C ^ 4 * B ^ 4 / (M : ℝ) ^ 2 := by ring
      linarith
    have hmono := integral_mono_of_nonneg (μ := μ)
      (Filter.Eventually.of_forall fun _ => sq_nonneg _)
      (integrable_const _) (Filter.Eventually.of_forall hpt)
    simpa using hmono
  have hsum_le : (∑ k : Fin M, ∫ ω, X k ω ^ 2 ∂μ) ≤
      (M : ℝ) * (4 * C ^ 4 * B ^ 4 / (M : ℝ) ^ 2) := by
    calc
      (∑ k : Fin M, ∫ ω, X k ω ^ 2 ∂μ)
        ≤ ∑ _k : Fin M, 4 * C ^ 4 * B ^ 4 / (M : ℝ) ^ 2 :=
          Finset.sum_le_sum fun k _ => hvar_le k
      _ = (M : ℝ) * (4 * C ^ 4 * B ^ 4 / (M : ℝ) ^ 2) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  calc
    (1 / 16 : ℝ) * ∑ k : Fin M, ∫ ω, X k ω ^ 2 ∂μ
      ≤ (1 / 16 : ℝ) * ((M : ℝ) * (4 * C ^ 4 * B ^ 4 / (M : ℝ) ^ 2)) :=
        mul_le_mul_of_nonneg_left hsum_le (by norm_num)
    _ = C ^ 4 * B ^ 4 / (4 * (M : ℝ)) := by
        field_simp [ne_of_gt hMpos]
        ring

/-- Source: barton_etheridge_veber2017, sec. 3. -/
theorem selectionTilt_L1_le_cauchy_schwarz {μ : Measure Ω} {w f : Ω → ℝ}
    (hw_meas : AEMeasurable w μ) (hw_nn : ∀ᵐ ω ∂μ, 0 ≤ w ω)
    (hw_L2 : MemLp w 2 μ) (hw_pos : 0 < ∫ ω, w ω ∂μ)
    (hf_L2 : MemLp f 2 μ) :
    (∫ ω, |f ω| ∂(selectionTilt μ w)) ≤
      (Real.sqrt (∫ ω, w ω ^ 2 ∂μ) / (∫ ω, w ω ∂μ)) * Real.sqrt (∫ ω, f ω ^ 2 ∂μ) := by
  rw [integral_selectionTilt hw_meas hw_nn hw_pos]
  have hcs := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ) Real.HolderConjugate.two_two
    hw_nn (Filter.Eventually.of_forall fun _ => abs_nonneg _)
    (by simpa [ENNReal.ofReal_ofNat] using hw_L2)
    (by simpa [ENNReal.ofReal_ofNat] using hf_L2.norm)
  have hrpow : ∀ (g : Ω → ℝ), (∫ ω, g ω ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) =
      Real.sqrt (∫ ω, g ω ^ 2 ∂μ) := fun g => by
    have heq : (fun ω => g ω ^ (2 : ℝ)) = fun ω => g ω ^ 2 := by
      funext ω; rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [heq, Real.sqrt_eq_rpow]
  have habs_sq : (fun ω => |f ω| ^ (2 : ℝ)) = fun ω => f ω ^ 2 := by
    funext ω
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs]
  rw [hrpow w, habs_sq, ← Real.sqrt_eq_rpow] at hcs
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right hcs (le_of_lt hw_pos)

/-- Source: barton_etheridge_veber2017, sec. 3. -/
theorem selectionTilt_condSegVar_concentration {M : ℕ} (hM : 1 ≤ M)
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (α : Fin M → ℝ) (G₁ G₂ : Ω → DiploidGenotype M)
    {C B V_seg : ℝ} (hC : 0 ≤ C) (hB : 0 ≤ B)
    (hα : ∀ k, |α k| ≤ C / Real.sqrt M)
    (hδ₁ : ∀ ω k, |alleleDiff (G₁ ω) k| ≤ B)
    (hδ₂ : ∀ ω k, |alleleDiff (G₂ ω) k| ≤ B)
    (hmeas : ∀ k, AEStronglyMeasurable
      (fun ω => alleleDiff (G₁ ω) k ^ 2 + alleleDiff (G₂ ω) k ^ 2) μ)
    (hmean : (1 / 4 : ℝ) * ∑ k : Fin M,
      α k ^ 2 * (∫ ω, (alleleDiff (G₁ ω) k ^ 2 + alleleDiff (G₂ ω) k ^ 2) ∂μ) = V_seg)
    (huncorr : ∀ k l : Fin M, k ≠ l →
      (∫ ω,
        ((alleleDiff (G₁ ω) k ^ 2 + alleleDiff (G₂ ω) k ^ 2) -
          ∫ ω', (alleleDiff (G₁ ω') k ^ 2 + alleleDiff (G₂ ω') k ^ 2) ∂μ) *
        ((alleleDiff (G₁ ω) l ^ 2 + alleleDiff (G₂ ω) l ^ 2) -
          ∫ ω', (alleleDiff (G₁ ω') l ^ 2 + alleleDiff (G₂ ω') l ^ 2) ∂μ) ∂μ) = 0)
    {w : Ω → ℝ} (hw_meas : AEMeasurable w μ) (hw_nn : ∀ᵐ ω ∂μ, 0 ≤ w ω)
    (hw_L2 : MemLp w 2 μ) (hw_pos : 0 < ∫ ω, w ω ∂μ) :
    (∫ ω, |condSegVar α (G₁ ω) (G₂ ω) - V_seg| ∂(selectionTilt μ w)) ≤
      (Real.sqrt (∫ ω, w ω ^ 2 ∂μ) / (∫ ω, w ω ∂μ)) * (C ^ 2 * B ^ 2 / (2 * Real.sqrt M)) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hf_meas : AEStronglyMeasurable (fun ω => condSegVar α (G₁ ω) (G₂ ω) - V_seg) μ := by
    unfold condSegVar
    have hsum : AEStronglyMeasurable
        (fun ω => ∑ k : Fin M,
          α k ^ 2 * (alleleDiff (G₁ ω) k ^ 2 + alleleDiff (G₂ ω) k ^ 2)) μ := by
      have heq : (fun ω => ∑ k : Fin M,
          α k ^ 2 * (alleleDiff (G₁ ω) k ^ 2 + alleleDiff (G₂ ω) k ^ 2)) =
          ∑ k : Fin M, fun ω => α k ^ 2 * (alleleDiff (G₁ ω) k ^ 2 + alleleDiff (G₂ ω) k ^ 2) := by
        funext ω; simp
      rw [heq]
      exact Finset.aestronglyMeasurable_sum Finset.univ fun k _ => (hmeas k).const_mul (α k ^ 2)
    exact (hsum.const_mul _).sub aestronglyMeasurable_const
  have hf_bdd : ∀ ω, |condSegVar α (G₁ ω) (G₂ ω) - V_seg| ≤ C ^ 2 * B ^ 2 / 2 + |V_seg| := by
    intro ω
    have hcv_nn : 0 ≤ condSegVar α (G₁ ω) (G₂ ω) := by
      unfold condSegVar
      exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun k _ => by positivity)
    have hcv_le : condSegVar α (G₁ ω) (G₂ ω) ≤ C ^ 2 * B ^ 2 / 2 := by
      unfold condSegVar
      have hk : ∀ k : Fin M, α k ^ 2 * (alleleDiff (G₁ ω) k ^ 2 + alleleDiff (G₂ ω) k ^ 2) ≤
          (C ^ 2 / (M : ℝ)) * (2 * B ^ 2) := fun k => by
        have ha2 : α k ^ 2 ≤ C ^ 2 / (M : ℝ) := by
          have h1 := pow_le_pow_left₀ (abs_nonneg _) (hα k) 2
          rw [sq_abs, div_pow, Real.sq_sqrt (le_of_lt hMpos)] at h1
          exact h1
        have hd1 : alleleDiff (G₁ ω) k ^ 2 ≤ B ^ 2 := by
          have := pow_le_pow_left₀ (abs_nonneg _) (hδ₁ ω k) 2
          rwa [sq_abs] at this
        have hd2 : alleleDiff (G₂ ω) k ^ 2 ≤ B ^ 2 := by
          have := pow_le_pow_left₀ (abs_nonneg _) (hδ₂ ω k) 2
          rwa [sq_abs] at this
        exact mul_le_mul ha2 (by linarith) (by positivity) (by positivity)
      calc
        (1 / 4 : ℝ) * ∑ k : Fin M, α k ^ 2 * (alleleDiff (G₁ ω) k ^ 2 + alleleDiff (G₂ ω) k ^ 2)
          ≤ (1 / 4 : ℝ) * ∑ _k : Fin M, (C ^ 2 / (M : ℝ)) * (2 * B ^ 2) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => hk k) (by norm_num)
        _ = (1 / 4 : ℝ) * ((M : ℝ) * ((C ^ 2 / (M : ℝ)) * (2 * B ^ 2))) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ = C ^ 2 * B ^ 2 / 2 := by field_simp [ne_of_gt hMpos]; ring
    have htri := abs_sub (condSegVar α (G₁ ω) (G₂ ω)) V_seg
    rw [abs_of_nonneg hcv_nn] at htri
    linarith
  have hf_L2 : MemLp (fun ω => condSegVar α (G₁ ω) (G₂ ω) - V_seg) 2 μ :=
    MemLp.of_bound hf_meas (C ^ 2 * B ^ 2 / 2 + |V_seg|)
      (Filter.Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hf_bdd ω)
  have hcs := selectionTilt_L1_le_cauchy_schwarz hw_meas hw_nn hw_L2 hw_pos hf_L2
  refine le_trans hcs ?_
  have hl2 := neutral_condSegVar_L2_concentration hM α G₁ G₂ hC hB hα hδ₁ hδ₂ hmeas hmean huncorr
  have hsqrt_le : Real.sqrt (∫ ω, (condSegVar α (G₁ ω) (G₂ ω) - V_seg) ^ 2 ∂μ) ≤
      C ^ 2 * B ^ 2 / (2 * Real.sqrt M) := by
    have h1 := Real.sqrt_le_sqrt hl2
    have h2 : Real.sqrt (C ^ 4 * B ^ 4 / (4 * (M : ℝ))) = C ^ 2 * B ^ 2 / (2 * Real.sqrt M) := by
      rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity),
        Real.sqrt_mul (by positivity),
        show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num),
        show C ^ 4 = (C ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg C),
        show B ^ 4 = (B ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg B)]
    linarith
  exact mul_le_mul_of_nonneg_left hsqrt_le
    (div_nonneg (Real.sqrt_nonneg _) (le_of_lt hw_pos))

end SelectionTiltAndConcentration

section BEVTheorem1WithSelection

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Source: barton_etheridge_veber2017, Thm 1. -/
theorem bev_theorem1_with_selection_charFun {N N' M : ℕ} (hM : 1 ≤ M)
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (α : Fin M → ℝ) (G₁ G₂ : Ω → Fin N' → DiploidGenotype M)
    (Z : Ω → Fin N → ℝ) (W : (Fin N → ℝ) → ℝ)
    (V_seg : Fin N' → ℝ) (hV_seg : ∀ u, 0 ≤ V_seg u)
    {C B : ℝ} (hC : 0 ≤ C) (hB : 0 ≤ B)
    (hα : ∀ k, |α k| ≤ C / Real.sqrt M)
    (hδ₁ : ∀ ω u k, |alleleDiff (G₁ ω u) k| ≤ B)
    (hδ₂ : ∀ ω u k, |alleleDiff (G₂ ω u) k| ≤ B)
    (hmeas : ∀ u k, AEStronglyMeasurable
      (fun ω => alleleDiff (G₁ ω u) k ^ 2 + alleleDiff (G₂ ω u) k ^ 2) μ)
    (hmean : ∀ u, (1 / 4 : ℝ) * ∑ k : Fin M,
      α k ^ 2 * (∫ ω, (alleleDiff (G₁ ω u) k ^ 2 + alleleDiff (G₂ ω u) k ^ 2) ∂μ) = V_seg u)
    (huncorr : ∀ u, ∀ k l : Fin M, k ≠ l →
      (∫ ω,
        ((alleleDiff (G₁ ω u) k ^ 2 + alleleDiff (G₂ ω u) k ^ 2) -
          ∫ ω', (alleleDiff (G₁ ω' u) k ^ 2 + alleleDiff (G₂ ω' u) k ^ 2) ∂μ) *
        ((alleleDiff (G₁ ω u) l ^ 2 + alleleDiff (G₂ ω u) l ^ 2) -
          ∫ ω', (alleleDiff (G₁ ω' u) l ^ 2 + alleleDiff (G₂ ω' u) l ^ 2) ∂μ) ∂μ) = 0)
    (hW_meas : AEMeasurable (fun ω => W (Z ω)) μ)
    (hW_nn : ∀ᵐ ω ∂μ, 0 ≤ W (Z ω))
    (hW_L2 : MemLp (fun ω => W (Z ω)) 2 μ)
    (hW_pos : 0 < ∫ ω, W (Z ω) ∂μ)
    (t : Fin N' → ℝ) :
    (∫ ω, ‖jointSegCharFun α (G₁ ω) (G₂ ω) t - multiGaussCharFun V_seg t‖
        ∂(selectionTilt μ (fun ω => W (Z ω)))) ≤
      (∑ u : Fin N', t u ^ 4) * C ^ 4 * B ^ 4 / (64 * Real.sqrt M) +
        (1 / 2 : ℝ) * (∑ u : Fin N', t u ^ 2) *
          (Real.sqrt (∫ ω, W (Z ω) ^ 2 ∂μ) / (∫ ω, W (Z ω) ∂μ)) *
          (C ^ 2 * B ^ 2 / (2 * Real.sqrt M)) := by
  set w : Ω → ℝ := fun ω => W (Z ω)
  have hW_int : Integrable w μ := hW_L2.integrable (by norm_num)
  have : IsProbabilityMeasure (selectionTilt μ w) :=
    selectionTilt_isProbabilityMeasure hW_nn hW_int hW_pos
  have hpt : ∀ ω,
      ‖jointSegCharFun α (G₁ ω) (G₂ ω) t - multiGaussCharFun V_seg t‖ ≤
        (∑ u : Fin N', t u ^ 4) * C ^ 4 * B ^ 4 / (64 * Real.sqrt M) +
          (1 / 2 : ℝ) * ∑ u : Fin N', t u ^ 2 * |condSegVar α (G₁ ω u) (G₂ ω u) - V_seg u| := by
    intro ω
    have htri := norm_sub_le_norm_sub_add_norm_sub
      (jointSegCharFun α (G₁ ω) (G₂ ω) t)
      (multiGaussCharFun (fun u => condSegVar α (G₁ ω u) (G₂ ω u)) t)
      (multiGaussCharFun V_seg t)
    have h1 := jointSegCharFun_gaussian_sqrt_rate hM α (G₁ ω) (G₂ ω) hα (hδ₁ ω) (hδ₂ ω) t
    have h2 := multiGaussCharFun_lip (fun u => condSegVar α (G₁ ω u) (G₂ ω u)) V_seg t
      (fun u => by
        unfold condSegVar
        exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun k _ => by positivity)) hV_seg
    linarith
  have hvar_int : ∀ u : Fin N',
      Integrable (fun ω => |condSegVar α (G₁ ω u) (G₂ ω u) - V_seg u|) (selectionTilt μ w) := by
    intro u
    have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
    have hf_meas :
        AEStronglyMeasurable (fun ω => |condSegVar α (G₁ ω u) (G₂ ω u) - V_seg u|) μ := by
      unfold condSegVar
      have hsum : AEStronglyMeasurable
          (fun ω => ∑ k : Fin M, α k ^ 2 * (alleleDiff (G₁ ω u) k ^ 2 + alleleDiff (G₂ ω u) k ^ 2))
          μ := by
        have heq : (fun ω => ∑ k : Fin M,
            α k ^ 2 * (alleleDiff (G₁ ω u) k ^ 2 + alleleDiff (G₂ ω u) k ^ 2)) =
            ∑ k : Fin M, fun ω =>
              α k ^ 2 * (alleleDiff (G₁ ω u) k ^ 2 + alleleDiff (G₂ ω u) k ^ 2) := by
          funext ω; simp
        rw [heq]
        exact Finset.aestronglyMeasurable_sum Finset.univ fun k _ => (hmeas u k).const_mul (α k ^ 2)
      exact ((hsum.const_mul _).sub aestronglyMeasurable_const).norm
    have hf_bdd : ∀ ω,
        |condSegVar α (G₁ ω u) (G₂ ω u) - V_seg u| ≤ C ^ 2 * B ^ 2 / 2 + |V_seg u| := by
      intro ω
      have hcv_nn : 0 ≤ condSegVar α (G₁ ω u) (G₂ ω u) := by
        unfold condSegVar
        exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun k _ => by positivity)
      have hcv_le : condSegVar α (G₁ ω u) (G₂ ω u) ≤ C ^ 2 * B ^ 2 / 2 := by
        unfold condSegVar
        have hk : ∀ k : Fin M,
            α k ^ 2 * (alleleDiff (G₁ ω u) k ^ 2 + alleleDiff (G₂ ω u) k ^ 2) ≤
            (C ^ 2 / (M : ℝ)) * (2 * B ^ 2) := fun k => by
          have ha2 : α k ^ 2 ≤ C ^ 2 / (M : ℝ) := by
            have h1 := pow_le_pow_left₀ (abs_nonneg _) (hα k) 2
            rw [sq_abs, div_pow, Real.sq_sqrt (le_of_lt hMpos)] at h1
            exact h1
          have hd1 : alleleDiff (G₁ ω u) k ^ 2 ≤ B ^ 2 := by
            have := pow_le_pow_left₀ (abs_nonneg _) (hδ₁ ω u k) 2
            rwa [sq_abs] at this
          have hd2 : alleleDiff (G₂ ω u) k ^ 2 ≤ B ^ 2 := by
            have := pow_le_pow_left₀ (abs_nonneg _) (hδ₂ ω u k) 2
            rwa [sq_abs] at this
          exact mul_le_mul ha2 (by linarith) (by positivity) (by positivity)
        calc
          (1 / 4 : ℝ) * ∑ k : Fin M,
              α k ^ 2 * (alleleDiff (G₁ ω u) k ^ 2 + alleleDiff (G₂ ω u) k ^ 2)
            ≤ (1 / 4 : ℝ) * ∑ _k : Fin M, (C ^ 2 / (M : ℝ)) * (2 * B ^ 2) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => hk k) (by norm_num)
          _ = (1 / 4 : ℝ) * ((M : ℝ) * ((C ^ 2 / (M : ℝ)) * (2 * B ^ 2))) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          _ = C ^ 2 * B ^ 2 / 2 := by field_simp [ne_of_gt hMpos]; ring
      have htri := abs_sub (condSegVar α (G₁ ω u) (G₂ ω u)) (V_seg u)
      rw [abs_of_nonneg hcv_nn] at htri
      linarith
    have hdom : Integrable (fun _ : Ω => C ^ 2 * B ^ 2 / 2 + |V_seg u|) (selectionTilt μ w) :=
      integrable_const _
    refine Integrable.mono' hdom
      (hf_meas.mono_ac (withDensity_absolutelyContinuous _ _))
      (Filter.Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_abs]; exact hf_bdd ω)
  have hRHS_int : Integrable (fun ω =>
      (∑ u : Fin N', t u ^ 4) * C ^ 4 * B ^ 4 / (64 * Real.sqrt M) +
        (1 / 2 : ℝ) * ∑ u : Fin N', t u ^ 2 * |condSegVar α (G₁ ω u) (G₂ ω u) - V_seg u|)
      (selectionTilt μ w) :=
    (integrable_const _).add
      ((integrable_finsetSum Finset.univ fun u _ => (hvar_int u).const_mul _).const_mul _)
  have hmono := integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
    hRHS_int (Filter.Eventually.of_forall hpt)
  refine le_trans hmono ?_
  rw [integral_add (integrable_const _)
      ((integrable_finsetSum Finset.univ fun u _ => (hvar_int u).const_mul _).const_mul _),
    integral_const, probReal_univ, one_smul, integral_const_mul,
    integral_finsetSum Finset.univ fun u _ => (hvar_int u).const_mul _]
  refine add_le_add le_rfl ?_
  have hconc : ∀ u : Fin N',
      (∫ ω, t u ^ 2 * |condSegVar α (G₁ ω u) (G₂ ω u) - V_seg u| ∂(selectionTilt μ w)) ≤
        t u ^ 2 * ((Real.sqrt (∫ ω, w ω ^ 2 ∂μ) / (∫ ω, w ω ∂μ)) *
          (C ^ 2 * B ^ 2 / (2 * Real.sqrt M))) := fun u => by
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left
      (selectionTilt_condSegVar_concentration hM α (fun ω => G₁ ω u) (fun ω => G₂ ω u)
        hC hB hα (fun ω => hδ₁ ω u) (fun ω => hδ₂ ω u) (hmeas u) (hmean u) (huncorr u)
        hW_meas hW_nn hW_L2 hW_pos) (sq_nonneg _)
  calc
    (1 / 2 : ℝ) * ∑ u : Fin N',
        ∫ ω, t u ^ 2 * |condSegVar α (G₁ ω u) (G₂ ω u) - V_seg u| ∂(selectionTilt μ w)
      ≤ (1 / 2 : ℝ) * ∑ u : Fin N',
          t u ^ 2 * ((Real.sqrt (∫ ω, w ω ^ 2 ∂μ) / (∫ ω, w ω ∂μ)) *
            (C ^ 2 * B ^ 2 / (2 * Real.sqrt M))) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun u _ => hconc u) (by norm_num)
    _ = (1 / 2 : ℝ) * (∑ u : Fin N', t u ^ 2) *
          (Real.sqrt (∫ ω, w ω ^ 2 ∂μ) / (∫ ω, w ω ∂μ)) *
          (C ^ 2 * B ^ 2 / (2 * Real.sqrt M)) := by
        rw [← Finset.sum_mul]; ring

/-- Source: barton_etheridge_veber2017, Thm 1. -/
theorem bev_theorem1_with_selection_smooth {N N' M : ℕ} (hM : 1 ≤ M)
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (α : Fin M → ℝ) (G₁ G₂ : Ω → Fin N' → DiploidGenotype M)
    (Z : Ω → Fin N → ℝ) (W : (Fin N → ℝ) → ℝ)
    (V_seg : Fin N' → ℝ) (hV_seg : ∀ u, 0 ≤ V_seg u)
    {C B L₂ L₃ : ℝ} (hC : 0 ≤ C) (hB : 0 ≤ B)
    (hα : ∀ k, |α k| ≤ C / Real.sqrt M)
    (hδ₁ : ∀ ω u k, |alleleDiff (G₁ ω u) k| ≤ B)
    (hδ₂ : ∀ ω u k, |alleleDiff (G₂ ω u) k| ≤ B)
    (hmeas : ∀ u k, AEStronglyMeasurable
      (fun ω => alleleDiff (G₁ ω u) k ^ 2 + alleleDiff (G₂ ω u) k ^ 2) μ)
    (hmean : ∀ u, (1 / 4 : ℝ) * ∑ k : Fin M,
      α k ^ 2 * (∫ ω, (alleleDiff (G₁ ω u) k ^ 2 + alleleDiff (G₂ ω u) k ^ 2) ∂μ) = V_seg u)
    (huncorr : ∀ u, ∀ k l : Fin M, k ≠ l →
      (∫ ω,
        ((alleleDiff (G₁ ω u) k ^ 2 + alleleDiff (G₂ ω u) k ^ 2) -
          ∫ ω', (alleleDiff (G₁ ω' u) k ^ 2 + alleleDiff (G₂ ω' u) k ^ 2) ∂μ) *
        ((alleleDiff (G₁ ω u) l ^ 2 + alleleDiff (G₂ ω u) l ^ 2) -
          ∫ ω', (alleleDiff (G₁ ω' u) l ^ 2 + alleleDiff (G₂ ω' u) l ^ 2) ∂μ) ∂μ) = 0)
    (hW_meas : AEMeasurable (fun ω => W (Z ω)) μ)
    (hW_nn : ∀ᵐ ω ∂μ, 0 ≤ W (Z ω))
    (hW_L2 : MemLp (fun ω => W (Z ω)) 2 μ)
    (hW_pos : 0 < ∫ ω, W (Z ω) ∂μ)
    {h : (Fin N' → ℝ) → ℝ} (hh2 : IsC2Bounded h L₂) (hh3 : IsC3Bounded h L₃) :
    (∫ ω, |∫ ξ, h (multiOffspringTrait α (G₁ ω) (G₂ ω) ξ) ∂(multiMeiosisLaw N' M) -
        ∫ x, h x ∂(multiGaussian (midparentTrait α (G₁ ω) (G₂ ω)) V_seg)|
        ∂(selectionTilt μ (fun ω => W (Z ω)))) ≤
      L₃ * (N' : ℝ) * C ^ 3 * B ^ 3 / (8 * Real.sqrt M) +
        (L₂ / 2) * (N' : ℝ) *
          (Real.sqrt (∫ ω, W (Z ω) ^ 2 ∂μ) / (∫ ω, W (Z ω) ∂μ)) *
          (C ^ 2 * B ^ 2 / (2 * Real.sqrt M)) := by
  set w : Ω → ℝ := fun ω => W (Z ω)
  have hW_int : Integrable w μ := hW_L2.integrable (by norm_num)
  have : IsProbabilityMeasure (selectionTilt μ w) :=
    selectionTilt_isProbabilityMeasure hW_nn hW_int hW_pos
  have hpt : ∀ ω,
      |∫ ξ, h (multiOffspringTrait α (G₁ ω) (G₂ ω) ξ) ∂(multiMeiosisLaw N' M) -
        ∫ x, h x ∂(multiGaussian (midparentTrait α (G₁ ω) (G₂ ω)) V_seg)| ≤
        L₃ * (N' : ℝ) * C ^ 3 * B ^ 3 / (8 * Real.sqrt M) +
          (L₂ / 2) * ∑ u : Fin N', |condSegVar α (G₁ ω u) (G₂ ω u) - V_seg u| := fun ω => by
    set A := ∫ ξ, h (multiOffspringTrait α (G₁ ω) (G₂ ω) ξ) ∂(multiMeiosisLaw N' M)
    set Mid := ∫ x, h x ∂(multiGaussian (midparentTrait α (G₁ ω) (G₂ ω))
      (fun u => condSegVar α (G₁ ω u) (G₂ ω u)))
    set G := ∫ x, h x ∂(multiGaussian (midparentTrait α (G₁ ω) (G₂ ω)) V_seg)
    have htri : |A - G| ≤ |A - Mid| + |Mid - G| := by
      have : A - G = (A - Mid) + (Mid - G) := by ring
      rw [this]; exact abs_add_le _ _
    have h1 := quenched_multivariate_lindeberg_C3 hM α (G₁ ω) (G₂ ω) hC hB hα (hδ₁ ω) (hδ₂ ω) hh3
    have h2 := multiGaussian_var_comparison_C2 (midparentTrait α (G₁ ω) (G₂ ω))
      (fun u => condSegVar α (G₁ ω u) (G₂ ω u)) V_seg
      (fun u => by
        unfold condSegVar
        exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun k _ => by positivity))
      hV_seg hh2
    linarith
  have hvar_int : ∀ u : Fin N',
      Integrable (fun ω => |condSegVar α (G₁ ω u) (G₂ ω u) - V_seg u|) (selectionTilt μ w) := by
    intro u
    have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
    have hf_meas :
        AEStronglyMeasurable (fun ω => |condSegVar α (G₁ ω u) (G₂ ω u) - V_seg u|) μ := by
      unfold condSegVar
      have hsum : AEStronglyMeasurable
          (fun ω => ∑ k : Fin M, α k ^ 2 * (alleleDiff (G₁ ω u) k ^ 2 + alleleDiff (G₂ ω u) k ^ 2))
          μ := by
        have heq : (fun ω => ∑ k : Fin M,
            α k ^ 2 * (alleleDiff (G₁ ω u) k ^ 2 + alleleDiff (G₂ ω u) k ^ 2)) =
            ∑ k : Fin M, fun ω =>
              α k ^ 2 * (alleleDiff (G₁ ω u) k ^ 2 + alleleDiff (G₂ ω u) k ^ 2) := by
          funext ω; simp
        rw [heq]
        exact Finset.aestronglyMeasurable_sum Finset.univ fun k _ => (hmeas u k).const_mul (α k ^ 2)
      exact ((hsum.const_mul _).sub aestronglyMeasurable_const).norm
    have hf_bdd : ∀ ω,
        |condSegVar α (G₁ ω u) (G₂ ω u) - V_seg u| ≤ C ^ 2 * B ^ 2 / 2 + |V_seg u| := by
      intro ω
      have hcv_nn : 0 ≤ condSegVar α (G₁ ω u) (G₂ ω u) := by
        unfold condSegVar
        exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun k _ => by positivity)
      have hcv_le : condSegVar α (G₁ ω u) (G₂ ω u) ≤ C ^ 2 * B ^ 2 / 2 := by
        unfold condSegVar
        have hk : ∀ k : Fin M,
            α k ^ 2 * (alleleDiff (G₁ ω u) k ^ 2 + alleleDiff (G₂ ω u) k ^ 2) ≤
            (C ^ 2 / (M : ℝ)) * (2 * B ^ 2) := fun k => by
          have ha2 : α k ^ 2 ≤ C ^ 2 / (M : ℝ) := by
            have h1 := pow_le_pow_left₀ (abs_nonneg _) (hα k) 2
            rw [sq_abs, div_pow, Real.sq_sqrt (le_of_lt hMpos)] at h1
            exact h1
          have hd1 : alleleDiff (G₁ ω u) k ^ 2 ≤ B ^ 2 := by
            have := pow_le_pow_left₀ (abs_nonneg _) (hδ₁ ω u k) 2
            rwa [sq_abs] at this
          have hd2 : alleleDiff (G₂ ω u) k ^ 2 ≤ B ^ 2 := by
            have := pow_le_pow_left₀ (abs_nonneg _) (hδ₂ ω u k) 2
            rwa [sq_abs] at this
          exact mul_le_mul ha2 (by linarith) (by positivity) (by positivity)
        calc
          (1 / 4 : ℝ) * ∑ k : Fin M,
              α k ^ 2 * (alleleDiff (G₁ ω u) k ^ 2 + alleleDiff (G₂ ω u) k ^ 2)
            ≤ (1 / 4 : ℝ) * ∑ _k : Fin M, (C ^ 2 / (M : ℝ)) * (2 * B ^ 2) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => hk k) (by norm_num)
          _ = (1 / 4 : ℝ) * ((M : ℝ) * ((C ^ 2 / (M : ℝ)) * (2 * B ^ 2))) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          _ = C ^ 2 * B ^ 2 / 2 := by field_simp [ne_of_gt hMpos]; ring
      have htri := abs_sub (condSegVar α (G₁ ω u) (G₂ ω u)) (V_seg u)
      rw [abs_of_nonneg hcv_nn] at htri
      linarith
    refine Integrable.mono' (integrable_const (C ^ 2 * B ^ 2 / 2 + |V_seg u|))
      (hf_meas.mono_ac (withDensity_absolutelyContinuous _ _))
      (Filter.Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_abs]; exact hf_bdd ω)
  have hRHS_int : Integrable (fun ω =>
      L₃ * (N' : ℝ) * C ^ 3 * B ^ 3 / (8 * Real.sqrt M) +
        (L₂ / 2) * ∑ u : Fin N', |condSegVar α (G₁ ω u) (G₂ ω u) - V_seg u|)
      (selectionTilt μ w) :=
    (integrable_const _).add
      ((integrable_finsetSum Finset.univ fun u _ => hvar_int u).const_mul _)
  have hmono := integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => abs_nonneg _)
    hRHS_int (Filter.Eventually.of_forall hpt)
  refine le_trans hmono ?_
  rw [integral_add (integrable_const _)
      ((integrable_finsetSum Finset.univ fun u _ => hvar_int u).const_mul _),
    integral_const, probReal_univ, one_smul, integral_const_mul,
    integral_finsetSum Finset.univ fun u _ => hvar_int u]
  refine add_le_add le_rfl ?_
  have hconc : ∀ u : Fin N',
      (∫ ω, |condSegVar α (G₁ ω u) (G₂ ω u) - V_seg u| ∂(selectionTilt μ w)) ≤
        (Real.sqrt (∫ ω, w ω ^ 2 ∂μ) / (∫ ω, w ω ∂μ)) * (C ^ 2 * B ^ 2 / (2 * Real.sqrt M)) :=
    fun u => selectionTilt_condSegVar_concentration hM α (fun ω => G₁ ω u) (fun ω => G₂ ω u)
      hC hB hα (fun ω => hδ₁ ω u) (fun ω => hδ₂ ω u) (hmeas u) (hmean u) (huncorr u)
      hW_meas hW_nn hW_L2 hW_pos
  calc
    L₂ / 2 * ∑ u : Fin N', ∫ ω, |condSegVar α (G₁ ω u) (G₂ ω u) - V_seg u| ∂(selectionTilt μ w)
      ≤ L₂ / 2 * ∑ _u : Fin N',
          (Real.sqrt (∫ ω, w ω ^ 2 ∂μ) / (∫ ω, w ω ∂μ)) * (C ^ 2 * B ^ 2 / (2 * Real.sqrt M)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun u _ => hconc u)
          (by linarith [hh2.L₂_nonneg])
    _ = L₂ / 2 * (N' : ℝ) *
          (Real.sqrt (∫ ω, w ω ^ 2 ∂μ) / (∫ ω, w ω ∂μ)) *
          (C ^ 2 * B ^ 2 / (2 * Real.sqrt M)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- Source: barton_etheridge_veber2017, Thm 1. -/
theorem bev_theorem1_with_selection_lipschitz_var {N N' M : ℕ} (hM : 1 ≤ M)
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (α : Fin M → ℝ) (G₁ G₂ : Ω → Fin N' → DiploidGenotype M)
    (Z : Ω → Fin N → ℝ) (W : (Fin N → ℝ) → ℝ)
    (V_seg : Fin N' → ℝ) (hV_seg : ∀ u, 0 < V_seg u)
    {C B L : ℝ} (hC : 0 ≤ C) (hB : 0 ≤ B) (hL : 0 ≤ L)
    (hα : ∀ k, |α k| ≤ C / Real.sqrt M)
    (hδ₁ : ∀ ω u k, |alleleDiff (G₁ ω u) k| ≤ B)
    (hδ₂ : ∀ ω u k, |alleleDiff (G₂ ω u) k| ≤ B)
    (hmeas : ∀ u k, AEStronglyMeasurable
      (fun ω => alleleDiff (G₁ ω u) k ^ 2 + alleleDiff (G₂ ω u) k ^ 2) μ)
    (hmean : ∀ u, (1 / 4 : ℝ) * ∑ k : Fin M,
      α k ^ 2 * (∫ ω, (alleleDiff (G₁ ω u) k ^ 2 + alleleDiff (G₂ ω u) k ^ 2) ∂μ) = V_seg u)
    (huncorr : ∀ u, ∀ k l : Fin M, k ≠ l →
      (∫ ω,
        ((alleleDiff (G₁ ω u) k ^ 2 + alleleDiff (G₂ ω u) k ^ 2) -
          ∫ ω', (alleleDiff (G₁ ω' u) k ^ 2 + alleleDiff (G₂ ω' u) k ^ 2) ∂μ) *
        ((alleleDiff (G₁ ω u) l ^ 2 + alleleDiff (G₂ ω u) l ^ 2) -
          ∫ ω', (alleleDiff (G₁ ω' u) l ^ 2 + alleleDiff (G₂ ω' u) l ^ 2) ∂μ) ∂μ) = 0)
    (hW_meas : AEMeasurable (fun ω => W (Z ω)) μ)
    (hW_nn : ∀ᵐ ω ∂μ, 0 ≤ W (Z ω))
    (hW_L2 : MemLp (fun ω => W (Z ω)) 2 μ)
    (hW_pos : 0 < ∫ ω, W (Z ω) ∂μ)
    {f : (Fin N' → ℝ) → ℝ} (hf_meas : Measurable f)
    (hf_lip : ∀ x y, |f x - f y| ≤ L * ∑ u : Fin N', |x u - y u|) :
    (∫ ω, |∫ x, f x ∂(multiGaussian (midparentTrait α (G₁ ω) (G₂ ω))
        (fun u => condSegVar α (G₁ ω u) (G₂ ω u))) -
        ∫ x, f x ∂(multiGaussian (midparentTrait α (G₁ ω) (G₂ ω)) V_seg)|
        ∂(selectionTilt μ (fun ω => W (Z ω)))) ≤
      L * (∑ u : Fin N', (Real.sqrt (V_seg u))⁻¹) *
        (Real.sqrt (∫ ω, W (Z ω) ^ 2 ∂μ) / (∫ ω, W (Z ω) ∂μ)) *
        (C ^ 2 * B ^ 2 / (2 * Real.sqrt M)) := by
  set w : Ω → ℝ := fun ω => W (Z ω)
  have hW_int : Integrable w μ := hW_L2.integrable (by norm_num)
  have : IsProbabilityMeasure (selectionTilt μ w) :=
    selectionTilt_isProbabilityMeasure hW_nn hW_int hW_pos
  have hpt : ∀ ω,
      |∫ x, f x ∂(multiGaussian (midparentTrait α (G₁ ω) (G₂ ω))
        (fun u => condSegVar α (G₁ ω u) (G₂ ω u))) -
        ∫ x, f x ∂(multiGaussian (midparentTrait α (G₁ ω) (G₂ ω)) V_seg)| ≤
        L * ∑ u : Fin N', |condSegVar α (G₁ ω u) (G₂ ω u) - V_seg u| / Real.sqrt (V_seg u) :=
    fun ω => multiGaussian_var_comparison_lipschitz (midparentTrait α (G₁ ω) (G₂ ω))
      (fun u => condSegVar α (G₁ ω u) (G₂ ω u)) V_seg
      (fun u => by
        unfold condSegVar
        exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun k _ => by positivity))
      hV_seg hL hf_meas hf_lip
  have hvar_int : ∀ u : Fin N',
      Integrable (fun ω => |condSegVar α (G₁ ω u) (G₂ ω u) - V_seg u| / Real.sqrt (V_seg u))
        (selectionTilt μ w) := by
    intro u
    have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
    have hf_m : AEStronglyMeasurable (fun ω => |condSegVar α (G₁ ω u) (G₂ ω u) - V_seg u|) μ := by
      unfold condSegVar
      have hsum : AEStronglyMeasurable
          (fun ω => ∑ k : Fin M, α k ^ 2 * (alleleDiff (G₁ ω u) k ^ 2 + alleleDiff (G₂ ω u) k ^ 2))
          μ := by
        have heq : (fun ω => ∑ k : Fin M,
            α k ^ 2 * (alleleDiff (G₁ ω u) k ^ 2 + alleleDiff (G₂ ω u) k ^ 2)) =
            ∑ k : Fin M, fun ω =>
              α k ^ 2 * (alleleDiff (G₁ ω u) k ^ 2 + alleleDiff (G₂ ω u) k ^ 2) := by
          funext ω; simp
        rw [heq]
        exact Finset.aestronglyMeasurable_sum Finset.univ fun k _ => (hmeas u k).const_mul (α k ^ 2)
      exact ((hsum.const_mul _).sub aestronglyMeasurable_const).norm
    have hf_bdd : ∀ ω,
        |condSegVar α (G₁ ω u) (G₂ ω u) - V_seg u| ≤ C ^ 2 * B ^ 2 / 2 + |V_seg u| := by
      intro ω
      have hcv_nn : 0 ≤ condSegVar α (G₁ ω u) (G₂ ω u) := by
        unfold condSegVar
        exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun k _ => by positivity)
      have hcv_le : condSegVar α (G₁ ω u) (G₂ ω u) ≤ C ^ 2 * B ^ 2 / 2 := by
        unfold condSegVar
        have hk : ∀ k : Fin M,
            α k ^ 2 * (alleleDiff (G₁ ω u) k ^ 2 + alleleDiff (G₂ ω u) k ^ 2) ≤
            (C ^ 2 / (M : ℝ)) * (2 * B ^ 2) := fun k => by
          have ha2 : α k ^ 2 ≤ C ^ 2 / (M : ℝ) := by
            have h1 := pow_le_pow_left₀ (abs_nonneg _) (hα k) 2
            rw [sq_abs, div_pow, Real.sq_sqrt (le_of_lt hMpos)] at h1
            exact h1
          have hd1 : alleleDiff (G₁ ω u) k ^ 2 ≤ B ^ 2 := by
            have := pow_le_pow_left₀ (abs_nonneg _) (hδ₁ ω u k) 2
            rwa [sq_abs] at this
          have hd2 : alleleDiff (G₂ ω u) k ^ 2 ≤ B ^ 2 := by
            have := pow_le_pow_left₀ (abs_nonneg _) (hδ₂ ω u k) 2
            rwa [sq_abs] at this
          exact mul_le_mul ha2 (by linarith) (by positivity) (by positivity)
        calc
          (1 / 4 : ℝ) * ∑ k : Fin M,
              α k ^ 2 * (alleleDiff (G₁ ω u) k ^ 2 + alleleDiff (G₂ ω u) k ^ 2)
            ≤ (1 / 4 : ℝ) * ∑ _k : Fin M, (C ^ 2 / (M : ℝ)) * (2 * B ^ 2) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => hk k) (by norm_num)
          _ = (1 / 4 : ℝ) * ((M : ℝ) * ((C ^ 2 / (M : ℝ)) * (2 * B ^ 2))) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          _ = C ^ 2 * B ^ 2 / 2 := by field_simp [ne_of_gt hMpos]; ring
      have htri := abs_sub (condSegVar α (G₁ ω u) (G₂ ω u)) (V_seg u)
      rw [abs_of_nonneg hcv_nn] at htri
      linarith
    have hdom : Integrable (fun _ : Ω => C ^ 2 * B ^ 2 / 2 + |V_seg u|) (selectionTilt μ w) :=
      integrable_const _
    exact (Integrable.mono' hdom
      (hf_m.mono_ac (withDensity_absolutelyContinuous _ _))
      (Filter.Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_abs]; exact hf_bdd ω)).div_const _
  have hRHS_int : Integrable (fun ω =>
      L * ∑ u : Fin N', |condSegVar α (G₁ ω u) (G₂ ω u) - V_seg u| / Real.sqrt (V_seg u))
      (selectionTilt μ w) :=
    (integrable_finsetSum Finset.univ fun u _ => hvar_int u).const_mul L
  have hmono := integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => abs_nonneg _)
    hRHS_int (Filter.Eventually.of_forall hpt)
  refine le_trans hmono ?_
  rw [integral_const_mul, integral_finsetSum Finset.univ fun u _ => hvar_int u]
  have hconc : ∀ u : Fin N',
      (∫ ω, |condSegVar α (G₁ ω u) (G₂ ω u) - V_seg u| / Real.sqrt (V_seg u)
        ∂(selectionTilt μ w)) ≤
      (Real.sqrt (V_seg u))⁻¹ * ((Real.sqrt (∫ ω, w ω ^ 2 ∂μ) / (∫ ω, w ω ∂μ)) *
        (C ^ 2 * B ^ 2 / (2 * Real.sqrt M))) := fun u => by
    rw [integral_div, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left
      (selectionTilt_condSegVar_concentration hM α (fun ω => G₁ ω u) (fun ω => G₂ ω u)
        hC hB hα (fun ω => hδ₁ ω u) (fun ω => hδ₂ ω u) (hmeas u) (hmean u) (huncorr u)
        hW_meas hW_nn hW_L2 hW_pos) (inv_nonneg.mpr (Real.sqrt_nonneg _))
  calc
    L * ∑ u : Fin N',
        ∫ ω, |condSegVar α (G₁ ω u) (G₂ ω u) - V_seg u| / Real.sqrt (V_seg u) ∂(selectionTilt μ w)
      ≤ L * ∑ u : Fin N', (Real.sqrt (V_seg u))⁻¹ *
          ((Real.sqrt (∫ ω, w ω ^ 2 ∂μ) / (∫ ω, w ω ∂μ)) *
            (C ^ 2 * B ^ 2 / (2 * Real.sqrt M))) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun u _ => hconc u) hL
    _ = L * (∑ u : Fin N', (Real.sqrt (V_seg u))⁻¹) *
          (Real.sqrt (∫ ω, w ω ^ 2 ∂μ) / (∫ ω, w ω ∂μ)) *
          (C ^ 2 * B ^ 2 / (2 * Real.sqrt M)) := by
        rw [← Finset.sum_mul]; ring

end BEVTheorem1WithSelection

section MultiGenerationSelection

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Source: barton_etheridge_veber2017, Thm 1, sec. 4. -/
def cumSelectionWeight {T N : ℕ} (W : Fin T → (Fin N → ℝ) → ℝ)
    (Z : Fin T → Ω → Fin N → ℝ) (ω : Ω) : ℝ :=
  ∏ g : Fin T, W g (Z g ω)

/-- Source: barton_etheridge_veber2017, Thm 1, sec. 4. -/
noncomputable def multiGenTilt {T N : ℕ} (μ : Measure Ω)
    (W : Fin T → (Fin N → ℝ) → ℝ) (Z : Fin T → Ω → Fin N → ℝ) : Measure Ω :=
  selectionTilt μ (cumSelectionWeight W Z)

/-- Source: barton_etheridge_veber2017, Thm 1, sec. 4. -/
noncomputable def iteratedSelectionTilt {N : ℕ} (μ : Measure Ω) :
    ∀ T : ℕ, (Fin T → (Fin N → ℝ) → ℝ) → (Fin T → Ω → Fin N → ℝ) → Measure Ω
  | 0, _, _ => μ
  | T + 1, W, Z =>
    selectionTilt (iteratedSelectionTilt μ T (fun g => W g.castSucc) (fun g => Z g.castSucc))
      (fun ω => W (Fin.last T) (Z (Fin.last T) ω))

/-- Source: barton_etheridge_veber2017, Thm 1, sec. 4. -/
theorem iteratedSelectionTilt_eq_multiGenTilt {N : ℕ} {μ : Measure Ω} [IsProbabilityMeasure μ] :
    ∀ (T : ℕ) (W : Fin T → (Fin N → ℝ) → ℝ) (Z : Fin T → Ω → Fin N → ℝ),
      (∀ g : Fin T, AEMeasurable (fun ω => W g (Z g ω)) μ) →
      (∀ g : Fin T, ∀ᵐ ω ∂μ, 0 ≤ W g (Z g ω)) →
      (∀ k : Fin (T + 1),
        0 < ∫ ω, (∏ g : Fin k.val,
          W ⟨g.val, lt_of_lt_of_le g.isLt (Nat.le_of_lt_succ k.isLt)⟩
            (Z ⟨g.val, lt_of_lt_of_le g.isLt (Nat.le_of_lt_succ k.isLt)⟩ ω)) ∂μ) →
      iteratedSelectionTilt μ T W Z = multiGenTilt μ W Z
  | 0, W, Z, _, _, _ => by
    unfold iteratedSelectionTilt multiGenTilt selectionTilt cumSelectionWeight
    simp [probReal_univ]
  | T + 1, W, Z, hmeas, hnn, hpos => by
    unfold iteratedSelectionTilt
    have ih := iteratedSelectionTilt_eq_multiGenTilt T
      (fun g => W g.castSucc) (fun g => Z g.castSucc)
      (fun g => hmeas g.castSucc) (fun g => hnn g.castSucc)
      (fun k => by
        simpa using hpos k.castSucc)
    rw [ih]
    unfold multiGenTilt
    have hprod_meas : AEMeasurable
        (cumSelectionWeight (fun g => W g.castSucc) (fun g => Z g.castSucc)) μ := by
      unfold cumSelectionWeight
      exact Finset.aemeasurable_fun_prod Finset.univ fun g _ => hmeas g.castSucc
    have hprod_nn : ∀ᵐ ω ∂μ,
        0 ≤ cumSelectionWeight (fun g => W g.castSucc) (fun g => Z g.castSucc) ω := by
      unfold cumSelectionWeight
      have hall : ∀ᵐ ω ∂μ, ∀ g : Fin T, 0 ≤ W g.castSucc (Z g.castSucc ω) :=
        ae_all_iff.mpr fun g => hnn g.castSucc
      filter_upwards [hall] with ω hω
      exact Finset.prod_nonneg fun g _ => hω g
    have hpos_T : 0 < ∫ ω,
        cumSelectionWeight (fun g => W g.castSucc) (fun g => Z g.castSucc) ω ∂μ := by
      convert hpos (Fin.castSucc (Fin.last T)) using 2
      funext ω; rfl
    have hpos_succ : 0 < ∫ ω,
        cumSelectionWeight (fun g => W g.castSucc) (fun g => Z g.castSucc) ω *
          W (Fin.last T) (Z (Fin.last T) ω) ∂μ := by
      have heq : (fun ω => cumSelectionWeight (fun g => W g.castSucc) (fun g => Z g.castSucc) ω *
          W (Fin.last T) (Z (Fin.last T) ω)) = cumSelectionWeight W Z := by
        funext ω
        unfold cumSelectionWeight
        rw [Fin.prod_univ_castSucc]
      rw [heq]
      convert hpos (Fin.last (T + 1)) using 2
      funext ω; rfl
    rw [selectionTilt_comp hprod_meas (hmeas (Fin.last T)) hprod_nn (hnn (Fin.last T))
      hpos_T hpos_succ]
    congr 1
    funext ω
    unfold cumSelectionWeight
    rw [Fin.prod_univ_castSucc]

/-- Source: barton_etheridge_veber2017, Thm 1, sec. 4. -/
theorem bev_multigen_selection_charFun {T N N' M : ℕ} (hM : 1 ≤ M)
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (α : Fin M → ℝ) (G₁ G₂ : Fin T → Ω → Fin N' → DiploidGenotype M)
    (Z : Fin T → Ω → Fin N → ℝ) (W : Fin T → (Fin N → ℝ) → ℝ)
    (V_seg : Fin T → Fin N' → ℝ) (hV_seg : ∀ g u, 0 ≤ V_seg g u)
    {C B : ℝ} (hC : 0 ≤ C) (hB : 0 ≤ B)
    (hα : ∀ k, |α k| ≤ C / Real.sqrt M)
    (hδ₁ : ∀ g ω u k, |alleleDiff (G₁ g ω u) k| ≤ B)
    (hδ₂ : ∀ g ω u k, |alleleDiff (G₂ g ω u) k| ≤ B)
    (hmeas : ∀ g u k, AEStronglyMeasurable
      (fun ω => alleleDiff (G₁ g ω u) k ^ 2 + alleleDiff (G₂ g ω u) k ^ 2) μ)
    (hmean : ∀ g u, (1 / 4 : ℝ) * ∑ k : Fin M,
      α k ^ 2 * (∫ ω, (alleleDiff (G₁ g ω u) k ^ 2 + alleleDiff (G₂ g ω u) k ^ 2) ∂μ) =
        V_seg g u)
    (huncorr : ∀ g u, ∀ k l : Fin M, k ≠ l →
      (∫ ω,
        ((alleleDiff (G₁ g ω u) k ^ 2 + alleleDiff (G₂ g ω u) k ^ 2) -
          ∫ ω', (alleleDiff (G₁ g ω' u) k ^ 2 + alleleDiff (G₂ g ω' u) k ^ 2) ∂μ) *
        ((alleleDiff (G₁ g ω u) l ^ 2 + alleleDiff (G₂ g ω u) l ^ 2) -
          ∫ ω', (alleleDiff (G₁ g ω' u) l ^ 2 + alleleDiff (G₂ g ω' u) l ^ 2) ∂μ) ∂μ) = 0)
    (hW_meas : AEMeasurable (cumSelectionWeight W Z) μ)
    (hW_nn : ∀ᵐ ω ∂μ, 0 ≤ cumSelectionWeight W Z ω)
    (hW_L2 : MemLp (cumSelectionWeight W Z) 2 μ)
    (hW_pos : 0 < ∫ ω, cumSelectionWeight W Z ω ∂μ)
    (t : Fin T → Fin N' → ℝ) :
    (∑ g : Fin T,
      ∫ ω, ‖jointSegCharFun α (G₁ g ω) (G₂ g ω) (t g) - multiGaussCharFun (V_seg g) (t g)‖
        ∂(multiGenTilt μ W Z)) ≤
      ∑ g : Fin T,
        ((∑ u : Fin N', t g u ^ 4) * C ^ 4 * B ^ 4 / (64 * Real.sqrt M) +
          (1 / 2 : ℝ) * (∑ u : Fin N', t g u ^ 2) *
            (Real.sqrt (∫ ω, cumSelectionWeight W Z ω ^ 2 ∂μ) /
              (∫ ω, cumSelectionWeight W Z ω ∂μ)) *
            (C ^ 2 * B ^ 2 / (2 * Real.sqrt M))) := by
  refine Finset.sum_le_sum fun g _ => ?_
  exact bev_theorem1_with_selection_charFun (N := 1) hM α (G₁ g) (G₂ g)
    (fun ω _ => cumSelectionWeight W Z ω) (fun z => z 0) (V_seg g) (hV_seg g)
    hC hB hα (hδ₁ g) (hδ₂ g) (hmeas g) (hmean g) (huncorr g)
    hW_meas hW_nn hW_L2 hW_pos (t g)

/-- Source: barton_etheridge_veber2017, Thm 1, sec. 4. -/
theorem bev_multigen_selection_smooth {T N N' M : ℕ} (hM : 1 ≤ M)
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (α : Fin M → ℝ) (G₁ G₂ : Fin T → Ω → Fin N' → DiploidGenotype M)
    (Z : Fin T → Ω → Fin N → ℝ) (W : Fin T → (Fin N → ℝ) → ℝ)
    (V_seg : Fin T → Fin N' → ℝ) (hV_seg : ∀ g u, 0 ≤ V_seg g u)
    {C B L₂ L₃ : ℝ} (hC : 0 ≤ C) (hB : 0 ≤ B)
    (hα : ∀ k, |α k| ≤ C / Real.sqrt M)
    (hδ₁ : ∀ g ω u k, |alleleDiff (G₁ g ω u) k| ≤ B)
    (hδ₂ : ∀ g ω u k, |alleleDiff (G₂ g ω u) k| ≤ B)
    (hmeas : ∀ g u k, AEStronglyMeasurable
      (fun ω => alleleDiff (G₁ g ω u) k ^ 2 + alleleDiff (G₂ g ω u) k ^ 2) μ)
    (hmean : ∀ g u, (1 / 4 : ℝ) * ∑ k : Fin M,
      α k ^ 2 * (∫ ω, (alleleDiff (G₁ g ω u) k ^ 2 + alleleDiff (G₂ g ω u) k ^ 2) ∂μ) =
        V_seg g u)
    (huncorr : ∀ g u, ∀ k l : Fin M, k ≠ l →
      (∫ ω,
        ((alleleDiff (G₁ g ω u) k ^ 2 + alleleDiff (G₂ g ω u) k ^ 2) -
          ∫ ω', (alleleDiff (G₁ g ω' u) k ^ 2 + alleleDiff (G₂ g ω' u) k ^ 2) ∂μ) *
        ((alleleDiff (G₁ g ω u) l ^ 2 + alleleDiff (G₂ g ω u) l ^ 2) -
          ∫ ω', (alleleDiff (G₁ g ω' u) l ^ 2 + alleleDiff (G₂ g ω' u) l ^ 2) ∂μ) ∂μ) = 0)
    (hW_meas : AEMeasurable (cumSelectionWeight W Z) μ)
    (hW_nn : ∀ᵐ ω ∂μ, 0 ≤ cumSelectionWeight W Z ω)
    (hW_L2 : MemLp (cumSelectionWeight W Z) 2 μ)
    (hW_pos : 0 < ∫ ω, cumSelectionWeight W Z ω ∂μ)
    {h : (Fin N' → ℝ) → ℝ} (hh2 : IsC2Bounded h L₂) (hh3 : IsC3Bounded h L₃) (g : Fin T) :
    (∫ ω, |∫ ξ, h (multiOffspringTrait α (G₁ g ω) (G₂ g ω) ξ) ∂(multiMeiosisLaw N' M) -
        ∫ x, h x ∂(multiGaussian (midparentTrait α (G₁ g ω) (G₂ g ω)) (V_seg g))|
        ∂(multiGenTilt μ W Z)) ≤
      L₃ * (N' : ℝ) * C ^ 3 * B ^ 3 / (8 * Real.sqrt M) +
        (L₂ / 2) * (N' : ℝ) *
          (Real.sqrt (∫ ω, cumSelectionWeight W Z ω ^ 2 ∂μ) /
            (∫ ω, cumSelectionWeight W Z ω ∂μ)) *
          (C ^ 2 * B ^ 2 / (2 * Real.sqrt M)) :=
  bev_theorem1_with_selection_smooth (N := 1) hM α (G₁ g) (G₂ g)
    (fun ω _ => cumSelectionWeight W Z ω) (fun z => z 0) (V_seg g) (hV_seg g)
    hC hB hα (hδ₁ g) (hδ₂ g) (hmeas g) (hmean g) (huncorr g)
    hW_meas hW_nn hW_L2 hW_pos hh2 hh3

end MultiGenerationSelection

section SelectionInstantiations

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Source: barton_etheridge_veber2017, sec. 5. -/
noncomputable def directionalWeight {N : ℕ} (β : ℝ) (z : Fin N → ℝ) : ℝ :=
  Real.exp (β * ∑ i : Fin N, z i)

/-- Source: barton_etheridge_veber2017, sec. 5. -/
noncomputable def stabilizingWeight {N : ℕ} (γ θ : ℝ) (z : Fin N → ℝ) : ℝ :=
  Real.exp (-γ * ∑ i : Fin N, (z i - θ) ^ 2)

/-- Source: barton_etheridge_veber2017, sec. 5. -/
noncomputable def truncationWeight {N : ℕ} (τ : ℝ) (z : Fin N → ℝ) : ℝ :=
  open Classical in
  if ∀ i : Fin N, τ ≤ z i then 1 else 0

/-- Source: barton_etheridge_veber2017, sec. 5. -/
theorem directionalWeight_bounds {N : ℕ} {β K : ℝ} (_hK : 0 ≤ K) {z : Fin N → ℝ}
    (hz : ∀ i, |z i| ≤ K) :
    Real.exp (-(|β| * (N : ℝ) * K)) ≤ directionalWeight β z ∧
      directionalWeight β z ≤ Real.exp (|β| * (N : ℝ) * K) := by
  unfold directionalWeight
  have hsum : |∑ i : Fin N, z i| ≤ (N : ℝ) * K := by
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    calc
      (∑ i : Fin N, |z i|) ≤ ∑ _i : Fin N, K := Finset.sum_le_sum fun i _ => hz i
      _ = (N : ℝ) * K := by simp
  have hmul : |β * ∑ i : Fin N, z i| ≤ |β| * (N : ℝ) * K := by
    rw [abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left hsum (abs_nonneg β)
  have hlr := abs_le.mp hmul
  exact ⟨Real.exp_le_exp.mpr hlr.1, Real.exp_le_exp.mpr hlr.2⟩

/-- Source: barton_etheridge_veber2017, sec. 5. -/
theorem stabilizingWeight_bounds {N : ℕ} {γ : ℝ} (hγ : 0 ≤ γ) (θ : ℝ) (z : Fin N → ℝ) :
    0 < stabilizingWeight γ θ z ∧ stabilizingWeight γ θ z ≤ 1 := by
  unfold stabilizingWeight
  refine ⟨Real.exp_pos _, Real.exp_le_one_iff.mpr ?_⟩
  have hsq : 0 ≤ ∑ i : Fin N, (z i - θ) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  nlinarith

/-- Source: barton_etheridge_veber2017, sec. 5. -/
theorem truncationWeight_bounds {N : ℕ} (τ : ℝ) (z : Fin N → ℝ) :
    0 ≤ truncationWeight τ z ∧ truncationWeight τ z ≤ 1 := by
  unfold truncationWeight
  split_ifs <;> norm_num

/-- Source: barton_etheridge_veber2017, sec. 5. -/
theorem directionalWeight_L2_ratio_le_of_subgaussian {N : ℕ}
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (Z : Ω → Fin N → ℝ) (hZ_meas : Measurable Z) {β σ_sg : ℝ}
    (hW_L2 : MemLp (fun ω => directionalWeight β (Z ω)) 2 μ)
    (hneg_int : Integrable (fun ω => Real.exp (-β * ∑ i : Fin N, Z ω i)) μ)
    (hSG_upper : (∫ ω, Real.exp (2 * β * ∑ i : Fin N, Z ω i) ∂μ) ≤
      Real.exp (2 * β ^ 2 * σ_sg ^ 2))
    (hSG_neg : (∫ ω, Real.exp (-β * ∑ i : Fin N, Z ω i) ∂μ) ≤
      Real.exp (β ^ 2 * σ_sg ^ 2 / 2)) :
    (0 < ∫ ω, directionalWeight β (Z ω) ∂μ) ∧
    ((∫ ω, directionalWeight β (Z ω) ^ 2 ∂μ) /
        (∫ ω, directionalWeight β (Z ω) ∂μ) ^ 2 ≤
      Real.exp (3 * β ^ 2 * σ_sg ^ 2)) ∧
    (Real.sqrt (∫ ω, directionalWeight β (Z ω) ^ 2 ∂μ) /
        (∫ ω, directionalWeight β (Z ω) ∂μ) ≤
      Real.exp ((3 / 2 : ℝ) * β ^ 2 * σ_sg ^ 2)) := by
  set S : Ω → ℝ := fun ω => ∑ i : Fin N, Z ω i
  have hS_meas : Measurable S :=
    Finset.measurable_sum Finset.univ fun i _ => (measurable_pi_apply i).comp hZ_meas
  set f : Ω → ℝ := fun ω => Real.exp (β * S ω / 2)
  set g : Ω → ℝ := fun ω => Real.exp (-β * S ω / 2)
  have hf_meas : Measurable f :=
    Real.continuous_exp.measurable.comp ((measurable_const.mul hS_meas).div_const 2)
  have hg_meas : Measurable g :=
    Real.continuous_exp.measurable.comp ((measurable_const.mul hS_meas).div_const 2)
  have hf_sq : (fun ω => f ω ^ 2) = fun ω => directionalWeight β (Z ω) := by
    funext ω
    unfold directionalWeight
    dsimp only [f, S]
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  have hg_sq : (fun ω => g ω ^ 2) = fun ω => Real.exp (-β * S ω) := by
    funext ω
    dsimp only [g, S]
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  have hfg : (fun ω => f ω * g ω) = fun _ => (1 : ℝ) := by
    funext ω
    dsimp only [f, g]
    rw [← Real.exp_add]
    have h0 : β * S ω / 2 + -β * S ω / 2 = 0 := by ring
    rw [h0, Real.exp_zero]
  have hf_L2 : MemLp f 2 μ := by
    rw [memLp_two_iff_integrable_sq hf_meas.aestronglyMeasurable, hf_sq]
    exact hW_L2.integrable (by norm_num)
  have hg_L2 : MemLp g 2 μ := by
    rw [memLp_two_iff_integrable_sq hg_meas.aestronglyMeasurable, hg_sq]
    exact hneg_int
  have hcs := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ) Real.HolderConjugate.two_two
    (Filter.Eventually.of_forall fun _ => le_of_lt (Real.exp_pos _))
    (Filter.Eventually.of_forall fun _ => le_of_lt (Real.exp_pos _))
    (by simpa [ENNReal.ofReal_ofNat] using hf_L2)
    (by simpa [ENNReal.ofReal_ofNat] using hg_L2)
  have hrpow : ∀ (h : Ω → ℝ), (∫ ω, h ω ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) =
      Real.sqrt (∫ ω, h ω ^ 2 ∂μ) := fun h => by
    have heq : (fun ω => h ω ^ (2 : ℝ)) = fun ω => h ω ^ 2 := by
      funext ω
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [heq, Real.sqrt_eq_rpow]
  rw [hfg, hrpow f, hrpow g, hf_sq, hg_sq] at hcs
  simp only [integral_const, probReal_univ, one_smul] at hcs
  have hW_int_nn : 0 ≤ ∫ ω, directionalWeight β (Z ω) ∂μ :=
    integral_nonneg fun _ => le_of_lt (Real.exp_pos _)
  have hneg_nn : 0 ≤ ∫ ω, Real.exp (-β * S ω) ∂μ :=
    integral_nonneg fun _ => le_of_lt (Real.exp_pos _)
  have hprod_ge : 1 ≤ (∫ ω, directionalWeight β (Z ω) ∂μ) * (∫ ω, Real.exp (-β * S ω) ∂μ) := by
    have hsq := pow_le_pow_left₀ (by norm_num) hcs 2
    rw [one_pow, mul_pow, Real.sq_sqrt hW_int_nn, Real.sq_sqrt hneg_nn] at hsq
    exact hsq
  have hW_pos : 0 < ∫ ω, directionalWeight β (Z ω) ∂μ := by
    by_contra hle
    push Not at hle
    nlinarith
  have hW_lo : Real.exp (-(β ^ 2 * σ_sg ^ 2 / 2)) ≤ ∫ ω, directionalWeight β (Z ω) ∂μ := by
    have h1 : 1 ≤ (∫ ω, directionalWeight β (Z ω) ∂μ) * Real.exp (β ^ 2 * σ_sg ^ 2 / 2) :=
      le_trans hprod_ge (mul_le_mul_of_nonneg_left hSG_neg hW_int_nn)
    have h2 := mul_le_mul_of_nonneg_right h1
      (le_of_lt (Real.exp_pos (-(β ^ 2 * σ_sg ^ 2 / 2))))
    rw [one_mul, mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one] at h2
    exact h2
  have hW_sq_eq : (fun ω => directionalWeight β (Z ω) ^ 2) = fun ω => Real.exp (2 * β * S ω) := by
    funext ω
    unfold directionalWeight
    dsimp only [S]
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  have hW_sq_le : (∫ ω, directionalWeight β (Z ω) ^ 2 ∂μ) ≤ Real.exp (2 * β ^ 2 * σ_sg ^ 2) := by
    rw [hW_sq_eq]
    exact hSG_upper
  have hW_sq_lo : Real.exp (-(β ^ 2 * σ_sg ^ 2)) ≤ (∫ ω, directionalWeight β (Z ω) ∂μ) ^ 2 := by
    have h := pow_le_pow_left₀ (le_of_lt (Real.exp_pos _)) hW_lo 2
    rw [sq, ← Real.exp_add] at h
    have heq : -(β ^ 2 * σ_sg ^ 2 / 2) + -(β ^ 2 * σ_sg ^ 2 / 2) = -(β ^ 2 * σ_sg ^ 2) := by ring
    rwa [heq] at h
  have hratio_sq : (∫ ω, directionalWeight β (Z ω) ^ 2 ∂μ) /
      (∫ ω, directionalWeight β (Z ω) ∂μ) ^ 2 ≤ Real.exp (3 * β ^ 2 * σ_sg ^ 2) := by
    have hdiv := div_le_div₀ (le_of_lt (Real.exp_pos _)) hW_sq_le (Real.exp_pos _) hW_sq_lo
    have hexp : Real.exp (2 * β ^ 2 * σ_sg ^ 2) / Real.exp (-(β ^ 2 * σ_sg ^ 2)) =
        Real.exp (3 * β ^ 2 * σ_sg ^ 2) := by
      rw [← Real.exp_sub]
      congr 1
      ring
    linarith
  have hratio_sqrt : Real.sqrt (∫ ω, directionalWeight β (Z ω) ^ 2 ∂μ) /
      (∫ ω, directionalWeight β (Z ω) ∂μ) ≤ Real.exp ((3 / 2 : ℝ) * β ^ 2 * σ_sg ^ 2) := by
    have h1 := Real.sqrt_le_sqrt hratio_sq
    rw [Real.sqrt_div (integral_nonneg fun _ => sq_nonneg _), Real.sqrt_sq (le_of_lt hW_pos)] at h1
    have h2 : Real.sqrt (Real.exp (3 * β ^ 2 * σ_sg ^ 2)) =
        Real.exp ((3 / 2 : ℝ) * β ^ 2 * σ_sg ^ 2) := by
      rw [← Real.sqrt_sq (le_of_lt (Real.exp_pos ((3 / 2 : ℝ) * β ^ 2 * σ_sg ^ 2)))]
      congr 1
      rw [← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
    linarith
  exact ⟨hW_pos, hratio_sq, hratio_sqrt⟩

/-- Source: barton_etheridge_veber2017, Thm 1, sec. 5. -/
theorem bev_directional_selection {N N' M : ℕ} (hM : 1 ≤ M)
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (α : Fin M → ℝ) (G₁ G₂ : Ω → Fin N' → DiploidGenotype M)
    (Z : Ω → Fin N → ℝ) (hZ_meas : Measurable Z) {β σ_sg : ℝ}
    (hW_L2 : MemLp (fun ω => directionalWeight β (Z ω)) 2 μ)
    (hneg_int : Integrable (fun ω => Real.exp (-β * ∑ i : Fin N, Z ω i)) μ)
    (hSG_upper : (∫ ω, Real.exp (2 * β * ∑ i : Fin N, Z ω i) ∂μ) ≤
      Real.exp (2 * β ^ 2 * σ_sg ^ 2))
    (hSG_neg : (∫ ω, Real.exp (-β * ∑ i : Fin N, Z ω i) ∂μ) ≤
      Real.exp (β ^ 2 * σ_sg ^ 2 / 2))
    (V_seg : Fin N' → ℝ) (hV_seg : ∀ u, 0 ≤ V_seg u)
    {C B : ℝ} (hC : 0 ≤ C) (hB : 0 ≤ B)
    (hα : ∀ k, |α k| ≤ C / Real.sqrt M)
    (hδ₁ : ∀ ω u k, |alleleDiff (G₁ ω u) k| ≤ B)
    (hδ₂ : ∀ ω u k, |alleleDiff (G₂ ω u) k| ≤ B)
    (hmeas : ∀ u k, AEStronglyMeasurable
      (fun ω => alleleDiff (G₁ ω u) k ^ 2 + alleleDiff (G₂ ω u) k ^ 2) μ)
    (hmean : ∀ u, (1 / 4 : ℝ) * ∑ k : Fin M,
      α k ^ 2 * (∫ ω, (alleleDiff (G₁ ω u) k ^ 2 + alleleDiff (G₂ ω u) k ^ 2) ∂μ) = V_seg u)
    (huncorr : ∀ u, ∀ k l : Fin M, k ≠ l →
      (∫ ω,
        ((alleleDiff (G₁ ω u) k ^ 2 + alleleDiff (G₂ ω u) k ^ 2) -
          ∫ ω', (alleleDiff (G₁ ω' u) k ^ 2 + alleleDiff (G₂ ω' u) k ^ 2) ∂μ) *
        ((alleleDiff (G₁ ω u) l ^ 2 + alleleDiff (G₂ ω u) l ^ 2) -
          ∫ ω', (alleleDiff (G₁ ω' u) l ^ 2 + alleleDiff (G₂ ω' u) l ^ 2) ∂μ) ∂μ) = 0)
    (t : Fin N' → ℝ) :
    (∫ ω, ‖jointSegCharFun α (G₁ ω) (G₂ ω) t - multiGaussCharFun V_seg t‖
        ∂(selectionTilt μ (fun ω => directionalWeight β (Z ω)))) ≤
      (∑ u : Fin N', t u ^ 4) * C ^ 4 * B ^ 4 / (64 * Real.sqrt M) +
        (1 / 2 : ℝ) * (∑ u : Fin N', t u ^ 2) *
          Real.exp ((3 / 2 : ℝ) * β ^ 2 * σ_sg ^ 2) *
          (C ^ 2 * B ^ 2 / (2 * Real.sqrt M)) := by
  have hW_meas : Measurable (fun ω => directionalWeight β (Z ω)) := by
    unfold directionalWeight
    refine Real.continuous_exp.measurable.comp (measurable_const.mul ?_)
    exact Finset.measurable_sum Finset.univ fun i _ => (measurable_pi_apply i).comp hZ_meas
  have hW_nn : ∀ᵐ ω ∂μ, 0 ≤ directionalWeight β (Z ω) :=
    Filter.Eventually.of_forall fun ω => le_of_lt (Real.exp_pos _)
  have hsg :=
    directionalWeight_L2_ratio_le_of_subgaussian Z hZ_meas hW_L2 hneg_int hSG_upper hSG_neg
  have hmain := bev_theorem1_with_selection_charFun hM α G₁ G₂ Z (directionalWeight β)
    V_seg hV_seg hC hB hα hδ₁ hδ₂ hmeas hmean huncorr
    hW_meas.aemeasurable hW_nn hW_L2 hsg.1 t
  refine le_trans hmain ?_
  have hratio := hsg.2.2
  have hsum_nn : 0 ≤ (1 / 2 : ℝ) * ∑ u : Fin N', t u ^ 2 :=
    mul_nonneg (by norm_num) (Finset.sum_nonneg fun u _ => sq_nonneg _)
  have hcb_nn : 0 ≤ C ^ 2 * B ^ 2 / (2 * Real.sqrt M) := by positivity
  gcongr

/-- Source: barton_etheridge_veber2017, Thm 1, sec. 5. -/
theorem bev_stabilizing_selection {N N' M : ℕ} (hM : 1 ≤ M)
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (α : Fin M → ℝ) (G₁ G₂ : Ω → Fin N' → DiploidGenotype M)
    (Z : Ω → Fin N → ℝ) (hZ_meas : Measurable Z) {γ : ℝ} (hγ : 0 ≤ γ) (θ : ℝ)
    (V_seg : Fin N' → ℝ) (hV_seg : ∀ u, 0 ≤ V_seg u)
    {C B : ℝ} (hC : 0 ≤ C) (hB : 0 ≤ B)
    (hα : ∀ k, |α k| ≤ C / Real.sqrt M)
    (hδ₁ : ∀ ω u k, |alleleDiff (G₁ ω u) k| ≤ B)
    (hδ₂ : ∀ ω u k, |alleleDiff (G₂ ω u) k| ≤ B)
    (hmeas : ∀ u k, AEStronglyMeasurable
      (fun ω => alleleDiff (G₁ ω u) k ^ 2 + alleleDiff (G₂ ω u) k ^ 2) μ)
    (hmean : ∀ u, (1 / 4 : ℝ) * ∑ k : Fin M,
      α k ^ 2 * (∫ ω, (alleleDiff (G₁ ω u) k ^ 2 + alleleDiff (G₂ ω u) k ^ 2) ∂μ) = V_seg u)
    (huncorr : ∀ u, ∀ k l : Fin M, k ≠ l →
      (∫ ω,
        ((alleleDiff (G₁ ω u) k ^ 2 + alleleDiff (G₂ ω u) k ^ 2) -
          ∫ ω', (alleleDiff (G₁ ω' u) k ^ 2 + alleleDiff (G₂ ω' u) k ^ 2) ∂μ) *
        ((alleleDiff (G₁ ω u) l ^ 2 + alleleDiff (G₂ ω u) l ^ 2) -
          ∫ ω', (alleleDiff (G₁ ω' u) l ^ 2 + alleleDiff (G₂ ω' u) l ^ 2) ∂μ) ∂μ) = 0)
    (t : Fin N' → ℝ) :
    (∫ ω, ‖jointSegCharFun α (G₁ ω) (G₂ ω) t - multiGaussCharFun V_seg t‖
        ∂(selectionTilt μ (fun ω => stabilizingWeight γ θ (Z ω)))) ≤
      (∑ u : Fin N', t u ^ 4) * C ^ 4 * B ^ 4 / (64 * Real.sqrt M) +
        (1 / 2 : ℝ) * (∑ u : Fin N', t u ^ 2) *
          ((∫ ω, stabilizingWeight γ θ (Z ω) ∂μ)⁻¹) *
          (C ^ 2 * B ^ 2 / (2 * Real.sqrt M)) := by
  have hW_meas : Measurable (fun ω => stabilizingWeight γ θ (Z ω)) := by
    unfold stabilizingWeight
    refine Real.continuous_exp.measurable.comp (measurable_const.mul ?_)
    exact Finset.measurable_sum Finset.univ fun i _ =>
      (((measurable_pi_apply i).comp hZ_meas).sub measurable_const).pow_const 2
  have hW_nn : ∀ᵐ ω ∂μ, 0 ≤ stabilizingWeight γ θ (Z ω) :=
    Filter.Eventually.of_forall fun ω => le_of_lt (stabilizingWeight_bounds hγ θ (Z ω)).1
  have hW_L2 : MemLp (fun ω => stabilizingWeight γ θ (Z ω)) 2 μ :=
    MemLp.of_bound hW_meas.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_of_pos (stabilizingWeight_bounds hγ θ (Z ω)).1]
        exact (stabilizingWeight_bounds hγ θ (Z ω)).2)
  have hW_pos : 0 < ∫ ω, stabilizingWeight γ θ (Z ω) ∂μ := by
    have hnn : 0 ≤ ∫ ω, stabilizingWeight γ θ (Z ω) ∂μ :=
      integral_nonneg fun ω => le_of_lt (stabilizingWeight_bounds hγ θ (Z ω)).1
    refine lt_of_le_of_ne hnn fun h0 => ?_
    have hne : (fun ω => stabilizingWeight γ θ (Z ω)) =ᵐ[μ] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun ω => le_of_lt (stabilizingWeight_bounds hγ θ (Z ω)).1)
        (hW_L2.integrable (by norm_num))).mp h0.symm
    have hpos_ae : ∀ᵐ ω ∂μ, False := by
      filter_upwards [hne] with ω hω
      have h := (stabilizingWeight_bounds hγ θ (Z ω)).1
      rw [Pi.zero_apply] at hω
      linarith
    rw [ae_iff] at hpos_ae
    simp at hpos_ae
  have hmain := bev_theorem1_with_selection_charFun hM α G₁ G₂ Z (stabilizingWeight γ θ)
    V_seg hV_seg hC hB hα hδ₁ hδ₂ hmeas hmean huncorr
    hW_meas.aemeasurable hW_nn hW_L2 hW_pos t
  refine le_trans hmain ?_
  have hsq_le : (∫ ω, stabilizingWeight γ θ (Z ω) ^ 2 ∂μ) ≤ 1 := by
    have h := integral_mono_of_nonneg (μ := μ) (Filter.Eventually.of_forall fun _ => sq_nonneg _)
      (integrable_const (1 : ℝ)) (Filter.Eventually.of_forall fun ω => by
        have hb := stabilizingWeight_bounds hγ θ (Z ω)
        change stabilizingWeight γ θ (Z ω) ^ 2 ≤ 1
        nlinarith [hb.1, hb.2])
    simpa using h
  have hsqrt_le : Real.sqrt (∫ ω, stabilizingWeight γ θ (Z ω) ^ 2 ∂μ) ≤ 1 := by
    have := Real.sqrt_le_sqrt hsq_le
    simpa using this
  have hratio : Real.sqrt (∫ ω, stabilizingWeight γ θ (Z ω) ^ 2 ∂μ) /
      (∫ ω, stabilizingWeight γ θ (Z ω) ∂μ) ≤ (∫ ω, stabilizingWeight γ θ (Z ω) ∂μ)⁻¹ := by
    rw [inv_eq_one_div]
    exact div_le_div_of_nonneg_right hsqrt_le (le_of_lt hW_pos)
  have hsum_nn : 0 ≤ (1 / 2 : ℝ) * ∑ u : Fin N', t u ^ 2 :=
    mul_nonneg (by norm_num) (Finset.sum_nonneg fun u _ => sq_nonneg _)
  have hcb_nn : 0 ≤ C ^ 2 * B ^ 2 / (2 * Real.sqrt M) := by positivity
  gcongr

/-- Source: barton_etheridge_veber2017, Thm 1, sec. 5. -/
theorem bev_truncation_selection {N N' M : ℕ} (hM : 1 ≤ M)
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (α : Fin M → ℝ) (G₁ G₂ : Ω → Fin N' → DiploidGenotype M)
    (Z : Ω → Fin N → ℝ) (hZ_meas : Measurable Z) (τ : ℝ)
    (hpass : 0 < μ.real {ω | ∀ i : Fin N, τ ≤ Z ω i})
    (V_seg : Fin N' → ℝ) (hV_seg : ∀ u, 0 ≤ V_seg u)
    {C B : ℝ} (hC : 0 ≤ C) (hB : 0 ≤ B)
    (hα : ∀ k, |α k| ≤ C / Real.sqrt M)
    (hδ₁ : ∀ ω u k, |alleleDiff (G₁ ω u) k| ≤ B)
    (hδ₂ : ∀ ω u k, |alleleDiff (G₂ ω u) k| ≤ B)
    (hmeas : ∀ u k, AEStronglyMeasurable
      (fun ω => alleleDiff (G₁ ω u) k ^ 2 + alleleDiff (G₂ ω u) k ^ 2) μ)
    (hmean : ∀ u, (1 / 4 : ℝ) * ∑ k : Fin M,
      α k ^ 2 * (∫ ω, (alleleDiff (G₁ ω u) k ^ 2 + alleleDiff (G₂ ω u) k ^ 2) ∂μ) = V_seg u)
    (huncorr : ∀ u, ∀ k l : Fin M, k ≠ l →
      (∫ ω,
        ((alleleDiff (G₁ ω u) k ^ 2 + alleleDiff (G₂ ω u) k ^ 2) -
          ∫ ω', (alleleDiff (G₁ ω' u) k ^ 2 + alleleDiff (G₂ ω' u) k ^ 2) ∂μ) *
        ((alleleDiff (G₁ ω u) l ^ 2 + alleleDiff (G₂ ω u) l ^ 2) -
          ∫ ω', (alleleDiff (G₁ ω' u) l ^ 2 + alleleDiff (G₂ ω' u) l ^ 2) ∂μ) ∂μ) = 0)
    (t : Fin N' → ℝ) :
    (∫ ω, ‖jointSegCharFun α (G₁ ω) (G₂ ω) t - multiGaussCharFun V_seg t‖
        ∂(selectionTilt μ (fun ω => truncationWeight τ (Z ω)))) ≤
      (∑ u : Fin N', t u ^ 4) * C ^ 4 * B ^ 4 / (64 * Real.sqrt M) +
        (1 / 2 : ℝ) * (∑ u : Fin N', t u ^ 2) *
          (Real.sqrt (μ.real {ω | ∀ i : Fin N, τ ≤ Z ω i}))⁻¹ *
          (C ^ 2 * B ^ 2 / (2 * Real.sqrt M)) := by
  set S : Set Ω := {ω | ∀ i : Fin N, τ ≤ Z ω i}
  have hS_meas : MeasurableSet S := by
    have hEq : S = ⋂ i : Fin N, {ω | τ ≤ Z ω i} := by ext ω; simp [S]
    rw [hEq]
    exact MeasurableSet.iInter fun i =>
      measurableSet_le measurable_const ((measurable_pi_apply i).comp hZ_meas)
  have hW_ind : (fun ω => truncationWeight τ (Z ω)) = Set.indicator S (fun _ => (1 : ℝ)) := by
    funext ω
    unfold truncationWeight Set.indicator
    by_cases h : ∀ i : Fin N, τ ≤ Z ω i <;> simp [S, h]
  have hW_meas : Measurable (fun ω => truncationWeight τ (Z ω)) := by
    rw [hW_ind]
    exact measurable_const.indicator hS_meas
  have hW_nn : ∀ᵐ ω ∂μ, 0 ≤ truncationWeight τ (Z ω) :=
    Filter.Eventually.of_forall fun ω => (truncationWeight_bounds τ (Z ω)).1
  have hW_L2 : MemLp (fun ω => truncationWeight τ (Z ω)) 2 μ :=
    MemLp.of_bound hW_meas.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (truncationWeight_bounds τ (Z ω)).1]
        exact (truncationWeight_bounds τ (Z ω)).2)
  have hW_int_eq : (∫ ω, truncationWeight τ (Z ω) ∂μ) = μ.real S := by
    rw [hW_ind, integral_indicator_const _ hS_meas, smul_eq_mul, mul_one]
  have hW_sq_eq : (∫ ω, truncationWeight τ (Z ω) ^ 2 ∂μ) = μ.real S := by
    have hsq : (fun ω => truncationWeight τ (Z ω) ^ 2) = fun ω => truncationWeight τ (Z ω) := by
      funext ω
      unfold truncationWeight
      split_ifs <;> norm_num
    rw [hsq, hW_int_eq]
  have hW_pos : 0 < ∫ ω, truncationWeight τ (Z ω) ∂μ := by rwa [hW_int_eq]
  have hmain := bev_theorem1_with_selection_charFun hM α G₁ G₂ Z (truncationWeight τ)
    V_seg hV_seg hC hB hα hδ₁ hδ₂ hmeas hmean huncorr
    hW_meas.aemeasurable hW_nn hW_L2 hW_pos t
  rw [hW_int_eq, hW_sq_eq] at hmain
  have hratio : Real.sqrt (μ.real S) / μ.real S = (Real.sqrt (μ.real S))⁻¹ := by
    set r : ℝ := Real.sqrt (μ.real S)
    have hpos : 0 < r := Real.sqrt_pos.mpr hpass
    have hsq : r ^ 2 = μ.real S := Real.sq_sqrt (le_of_lt hpass)
    rw [← hsq, sq]
    field_simp [ne_of_gt hpos]
  rwa [hratio] at hmain

end SelectionInstantiations

section ConcreteMLocusInstantiations

/-- Source: barton_etheridge_veber2017, sec. 2. -/
def boolToSign (b : Bool) : ℝ :=
  if b then 1 else -1

/-- Source: barton_etheridge_veber2017, secs. 2, 5. -/
abbrev DiploidFounderSpace (N M : ℕ) : Type := Fin M → Fin N → Bool × Bool

/-- Source: barton_etheridge_veber2017, secs. 2, 5. -/
noncomputable def founderLaw (N M : ℕ) : Measure (DiploidFounderSpace N M) :=
  (PMF.uniformOfFintype (DiploidFounderSpace N M)).toMeasure

instance founderLaw_isProbabilityMeasure (N M : ℕ) : IsProbabilityMeasure (founderLaw N M) := by
  unfold founderLaw
  infer_instance

private theorem uniformOfFintype_toMeasure_pi {ι α : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype α] [Nonempty α]
    [MeasurableSpace α] [MeasurableSingletonClass α] :
    (PMF.uniformOfFintype (ι → α)).toMeasure =
      Measure.pi (fun _ : ι => (PMF.uniformOfFintype α).toMeasure) := by
  classical
  refine (Measure.pi_eq fun s _ => ?_).symm
  rw [PMF.toMeasure_apply_fintype]
  have hcard_fn : Fintype.card (ι → α) = (Fintype.card α) ^ (Fintype.card ι) := by
    simp
  have hL : (∑ x : ι → α, (Set.univ.pi s).indicator (PMF.uniformOfFintype (ι → α)) x) =
      ((Finset.univ.filter (fun x : ι → α => ∀ i, x i ∈ s i)).card : ℝ≥0∞) *
        ((Fintype.card α : ℝ≥0∞)⁻¹) ^ (Fintype.card ι) := by
    have hind : ∀ x : ι → α,
        (Set.univ.pi s).indicator (PMF.uniformOfFintype (ι → α)) x =
          (Set.univ.pi s).indicator
            (fun _ => (((Fintype.card α) ^ (Fintype.card ι) : ℕ) : ℝ≥0∞)⁻¹) x := fun x => by
      simp only [Set.indicator]
      split_ifs <;> simp [PMF.uniformOfFintype_apply, hcard_fn]
    simp_rw [hind]
    rw [Finset.sum_indicator_eq_sum_filter, Finset.sum_const, nsmul_eq_mul]
    congr 1
    · congr 2; ext x; simp
    · push_cast; rw [ENNReal.inv_pow]
  have hR : (∏ i : ι, (PMF.uniformOfFintype α).toMeasure (s i)) =
      (∏ i : ι, ((Finset.univ.filter (· ∈ s i)).card : ℝ≥0∞)) *
        ((Fintype.card α : ℝ≥0∞)⁻¹) ^ (Fintype.card ι) := by
    have h1 : ∀ i : ι, (PMF.uniformOfFintype α).toMeasure (s i) =
        ((Finset.univ.filter (· ∈ s i)).card : ℝ≥0∞) * (Fintype.card α : ℝ≥0∞)⁻¹ := fun i => by
      rw [PMF.toMeasure_apply_fintype, Finset.sum_indicator_eq_sum_filter]
      simp [PMF.uniformOfFintype_apply, Finset.sum_const, nsmul_eq_mul]
    simp_rw [h1, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
  rw [hL, hR]
  congr 1
  norm_cast
  have hcard : Finset.univ.filter (fun x : ι → α => ∀ i, x i ∈ s i) =
      Fintype.piFinset (fun i => Finset.univ.filter (· ∈ s i)) := by
    ext x
    simp [Fintype.mem_piFinset]
  rw [hcard, Fintype.card_piFinset]

private theorem memLp_two_of_finite {Ω : Type*} [Finite Ω] [MeasurableSpace Ω]
    [DiscreteMeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] (f : Ω → ℝ) :
    MemLp f 2 μ := by
  have : Fintype Ω := Fintype.ofFinite Ω
  exact MemLp.of_bound (measurable_of_finite f).aestronglyMeasurable (∑ ω' : Ω, |f ω'|)
    (Filter.Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs]
      exact Finset.single_le_sum (f := fun ω' => |f ω'|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ ω))

private theorem integrable_of_finite {Ω : Type*} [Finite Ω] [MeasurableSpace Ω]
    [DiscreteMeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] (f : Ω → ℝ) :
    Integrable f μ :=
  (memLp_two_of_finite f).integrable (by norm_num)

private theorem pi_coord_cov_eq_zero {M : ℕ} {α : Type*} [MeasurableSpace α]
    (ν : Measure α) [IsProbabilityMeasure ν]
    (f : Fin M → α → ℝ) (hf : ∀ k, AEStronglyMeasurable (f k) ν)
    (hint : ∀ k, Integrable (f k) ν) {k l : Fin M} (hkl : k ≠ l) :
    (∫ ω, (f k (ω k) - ∫ ω', f k (ω' k) ∂(Measure.pi fun _ : Fin M => ν)) *
        (f l (ω l) - ∫ ω', f l (ω' l) ∂(Measure.pi fun _ : Fin M => ν))
      ∂(Measure.pi fun _ : Fin M => ν)) = 0 := by
  have heval : ∀ j : Fin M,
      (∫ ω', f j (ω' j) ∂(Measure.pi fun _ : Fin M => ν)) = ∫ x, f j x ∂ν := fun j => by
    have hmp := measurePreserving_eval (fun _ : Fin M => ν) j
    conv_rhs => rw [← hmp.map_eq]
    rw [integral_map (measurable_pi_apply j).aemeasurable (by rw [hmp.map_eq]; exact hf j)]
  set g : Fin M → α → ℝ := fun j x => f j x - ∫ y, f j y ∂ν
  have hg_zero : ∫ x, g k x ∂ν = 0 := by
    dsimp only [g]
    rw [integral_sub (hint k) (integrable_const _), integral_const, probReal_univ, one_smul,
      sub_self]
  set F : Fin M → α → ℝ := fun j x => if j = k then g k x else if j = l then g l x else 1
  have hprod : ∀ ω : Fin M → α, (∏ j : Fin M, F j (ω j)) = g k (ω k) * g l (ω l) := fun ω => by
    rw [← Finset.mul_prod_erase Finset.univ (fun j => F j (ω j)) (Finset.mem_univ k)]
    have hl_mem : l ∈ Finset.univ.erase k := Finset.mem_erase.mpr ⟨hkl.symm, Finset.mem_univ l⟩
    rw [← Finset.mul_prod_erase (Finset.univ.erase k) (fun j => F j (ω j)) hl_mem]
    have hrest : (∏ j ∈ (Finset.univ.erase k).erase l, F j (ω j)) = 1 := by
      refine Finset.prod_eq_one fun j hj => ?_
      have hjl : j ≠ l := Finset.ne_of_mem_erase hj
      have hjk : j ≠ k := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hj)
      simp [F, hjk, hjl]
    rw [hrest, mul_one]
    simp [F, hkl.symm]
  have heq : (fun ω : Fin M → α =>
      (f k (ω k) - ∫ ω', f k (ω' k) ∂(Measure.pi fun _ : Fin M => ν)) *
        (f l (ω l) - ∫ ω', f l (ω' l) ∂(Measure.pi fun _ : Fin M => ν))) =
      fun ω => ∏ j : Fin M, F j (ω j) := by
    funext ω
    rw [hprod ω, heval k, heval l]
  rw [heq, integral_fintype_prod_eq_prod]
  refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
  simpa [F] using hg_zero

/-- Source: barton_etheridge_veber2017, secs. 2, 5. -/
theorem founderLaw_eq_pi (N M : ℕ) :
    founderLaw N M =
      Measure.pi (fun _ : Fin M => (PMF.uniformOfFintype (Fin N → Bool × Bool)).toMeasure) :=
  uniformOfFintype_toMeasure_pi

/-- Source: barton_etheridge_veber2017, sec. 2. -/
def founderGenotype {N M : ℕ} (ω : DiploidFounderSpace N M) (u : Fin N) : DiploidGenotype M :=
  fun k => (boolToSign (ω k u).1, boolToSign (ω k u).2)

/-- Source: barton_etheridge_veber2017, sec. 2. -/
def founderParent1 {N' M : ℕ} (ω : DiploidFounderSpace (2 * N') M) (u : Fin N') :
    DiploidGenotype M :=
  founderGenotype ω ⟨2 * u.val, by omega⟩

/-- Source: barton_etheridge_veber2017, sec. 2. -/
def founderParent2 {N' M : ℕ} (ω : DiploidFounderSpace (2 * N') M) (u : Fin N') :
    DiploidGenotype M :=
  founderGenotype ω ⟨2 * u.val + 1, by omega⟩

/-- Source: barton_etheridge_veber2017, sec. 2. -/
theorem founderGenotype_alleleDiff_le {N M : ℕ} (ω : DiploidFounderSpace N M) (u : Fin N)
    (k : Fin M) :
    |alleleDiff (founderGenotype ω u) k| ≤ 2 := by
  unfold alleleDiff founderGenotype boolToSign
  cases (ω k u).1 <;> cases (ω k u).2 <;> norm_num

private theorem integral_uniform_bool_prod (f : Bool × Bool → ℝ) :
    (∫ p, f p ∂(PMF.uniformOfFintype (Bool × Bool)).toMeasure) =
      (1 / 4 : ℝ) * (f (true, true) + f (true, false) + f (false, true) + f (false, false)) := by
  rw [PMF.integral_eq_sum]
  have hcard : Fintype.card (Bool × Bool) = 4 := by decide
  simp only [PMF.uniformOfFintype_apply, hcard, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    smul_eq_mul, ← Finset.mul_sum, Fintype.sum_prod_type, Fintype.sum_bool]
  norm_num
  ring

/-- Source: barton_etheridge_veber2017, sec. 5. -/
theorem cosh_le_exp_half_sq (x : ℝ) : Real.cosh x ≤ Real.exp (x ^ 2 / 2) := by
  have hderiv_cosh : ∀ t : ℝ, HasDerivAt Real.cosh (Real.sinh t) t := fun t => by
    have hfun : Real.cosh = fun u : ℝ => (Real.exp u + Real.exp (-u)) / 2 := by
      funext u; exact Real.cosh_eq u
    rw [hfun]
    have h1 : HasDerivAt (fun u : ℝ => Real.exp (-u)) (Real.exp (-t) * (-1)) t :=
      (Real.hasDerivAt_exp (-t)).comp t ((hasDerivAt_id t).neg)
    have h2 := ((Real.hasDerivAt_exp t).add h1).div_const 2
    convert h2 using 1
    rw [Real.sinh_eq]
    ring
  have hderiv_sinh : ∀ t : ℝ, HasDerivAt Real.sinh (Real.cosh t) t := fun t => by
    have hfun : Real.sinh = fun u : ℝ => (Real.exp u - Real.exp (-u)) / 2 := by
      funext u; exact Real.sinh_eq u
    rw [hfun]
    have h1 : HasDerivAt (fun u : ℝ => Real.exp (-u)) (Real.exp (-t) * (-1)) t :=
      (Real.hasDerivAt_exp (-t)).comp t ((hasDerivAt_id t).neg)
    have h2 := ((Real.hasDerivAt_exp t).sub h1).div_const 2
    convert h2 using 1
    rw [Real.cosh_eq]
    ring
  have hnonneg : ∀ y : ℝ, 0 ≤ y → Real.cosh y ≤ Real.exp (y ^ 2 / 2) := fun y hy => by
    have hsinh_le : ∀ z : ℝ, 0 ≤ z → Real.sinh z ≤ z * Real.cosh z := fun z hz => by
      set g : ℝ → ℝ := fun t => t * Real.cosh t - Real.sinh t
      have hdg : ∀ t, HasDerivAt g (t * Real.sinh t) t := fun t => by
        have h1 : HasDerivAt (fun t => t * Real.cosh t) (1 * Real.cosh t + t * Real.sinh t) t :=
          (hasDerivAt_id t).mul (hderiv_cosh t)
        have h2 := h1.sub (hderiv_sinh t)
        convert h2 using 1
        ring
      have hmono : MonotoneOn g (Set.Ici 0) := by
        refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
          (continuous_iff_continuousAt.mpr fun t => (hdg t).continuousAt).continuousOn
          (fun t _ => (hdg t).differentiableAt.differentiableWithinAt) fun t ht => ?_
        rw [(hdg t).deriv]
        have ht0 : 0 ≤ t := interior_subset ht
        have hsinh_nn : 0 ≤ Real.sinh t := by
          rw [Real.sinh_eq]
          have : Real.exp (-t) ≤ Real.exp t := Real.exp_le_exp.mpr (by linarith)
          linarith
        exact mul_nonneg ht0 hsinh_nn
      have hge := hmono (le_refl (0 : ℝ)) hz hz
      simp only [g, zero_mul, Real.sinh_zero, sub_self] at hge
      linarith
    set h : ℝ → ℝ := fun t => Real.exp (-(t ^ 2 / 2)) * Real.cosh t
    have hdh : ∀ t, HasDerivAt h (Real.exp (-(t ^ 2 / 2)) * (Real.sinh t - t * Real.cosh t)) t :=
      fun t => by
        have h1 : HasDerivAt (fun t : ℝ => -(t ^ 2 / 2)) (-t) t := by
          have := ((hasDerivAt_pow 2 t).div_const 2).neg
          convert this using 1
          ring
        have h2 : HasDerivAt (fun t : ℝ => Real.exp (-(t ^ 2 / 2)))
            (Real.exp (-(t ^ 2 / 2)) * (-t)) t :=
          (Real.hasDerivAt_exp _).comp t h1
        have h3 := h2.mul (hderiv_cosh t)
        convert h3 using 1
        ring
    have hanti : AntitoneOn h (Set.Ici 0) := by
      refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
        (continuous_iff_continuousAt.mpr fun t => (hdh t).continuousAt).continuousOn
        (fun t _ => (hdh t).differentiableAt.differentiableWithinAt) fun t ht => ?_
      rw [(hdh t).deriv]
      have ht0 : 0 ≤ t := interior_subset ht
      have hs := hsinh_le t ht0
      exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt (Real.exp_pos _)) (by linarith)
    have hle := hanti (le_refl (0 : ℝ)) hy hy
    simp only [h, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, neg_zero,
      Real.exp_zero, Real.cosh_zero, mul_one] at hle
    have hmul := mul_le_mul_of_nonneg_left hle (le_of_lt (Real.exp_pos (y ^ 2 / 2)))
    rw [mul_one, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at hmul
    exact hmul
  rcases le_total 0 x with hx | hx
  · exact hnonneg x hx
  · have h := hnonneg (-x) (by linarith)
    simpa [Real.cosh_neg] using h

/-- Source: barton_etheridge_veber2017, sec. 5. -/
theorem founder_trait_mgf_eq_prod {N M : ℕ} (α : Fin M → ℝ) (t : ℝ) :
    (∫ ω, Real.exp (t * ∑ i : Fin N, traitValue α (founderGenotype ω i)) ∂(founderLaw N M)) =
      ∏ k : Fin M, Real.cosh (t * α k) ^ (2 * N) := by
  rw [founderLaw_eq_pi]
  have hsplit : ∀ ω : DiploidFounderSpace N M,
      Real.exp (t * ∑ i : Fin N, traitValue α (founderGenotype ω i)) =
        ∏ k : Fin M, ∏ i : Fin N,
          (Real.exp (t * α k * boolToSign (ω k i).1) *
            Real.exp (t * α k * boolToSign (ω k i).2)) := fun ω => by
    have hsum : t * ∑ i : Fin N, traitValue α (founderGenotype ω i) =
        ∑ k : Fin M, ∑ i : Fin N,
          (t * α k * boolToSign (ω k i).1 + t * α k * boolToSign (ω k i).2) := by
      unfold traitValue founderGenotype
      rw [Finset.mul_sum]
      conv_lhs =>
        arg 2; ext i
        rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [hsum, Real.exp_sum]
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [Real.exp_sum]
    refine Finset.prod_congr rfl fun i _ => Real.exp_add _ _
  simp_rw [hsplit]
  have hpi1 := integral_fintype_prod_eq_prod
    (μ := fun _ : Fin M => (PMF.uniformOfFintype (Fin N → Bool × Bool)).toMeasure)
    (fun k x => ∏ i : Fin N,
      (Real.exp (t * α k * boolToSign (x i).1) * Real.exp (t * α k * boolToSign (x i).2)))
  rw [hpi1]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [uniformOfFintype_toMeasure_pi]
  have hpi2 := integral_fintype_prod_eq_prod
    (μ := fun _ : Fin N => (PMF.uniformOfFintype (Bool × Bool)).toMeasure)
    (fun (_i : Fin N) (p : Bool × Bool) =>
      Real.exp (t * α k * boolToSign p.1) * Real.exp (t * α k * boolToSign p.2))
  rw [hpi2]
  have hsingle :
      (∫ p : Bool × Bool,
          Real.exp (t * α k * boolToSign p.1) * Real.exp (t * α k * boolToSign p.2)
          ∂(PMF.uniformOfFintype (Bool × Bool)).toMeasure) =
        Real.cosh (t * α k) ^ 2 := by
    rw [integral_uniform_bool_prod]
    simp only [boolToSign, ite_true, Bool.false_eq_true, ite_false, mul_one, mul_neg, Real.cosh_eq]
    ring
  simp_rw [hsingle]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul]

/-- Source: barton_etheridge_veber2017, sec. 5. -/
theorem founder_trait_mgf_le_exp {N M : ℕ} (hM : 1 ≤ M) (α : Fin M → ℝ)
    {C : ℝ} (_hC : 0 ≤ C) (hα : ∀ k, |α k| ≤ C / Real.sqrt M) (t : ℝ) :
    (∫ ω, Real.exp (t * ∑ i : Fin N, traitValue α (founderGenotype ω i)) ∂(founderLaw N M)) ≤
      Real.exp (t ^ 2 * (N : ℝ) * C ^ 2) := by
  rw [founder_trait_mgf_eq_prod]
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hterm : ∀ k : Fin M,
      Real.cosh (t * α k) ^ (2 * N) ≤ Real.exp ((N : ℝ) * t ^ 2 * (C ^ 2 / (M : ℝ))) := fun k => by
    have h1 : Real.cosh (t * α k) ^ (2 * N) ≤ Real.exp ((t * α k) ^ 2 / 2) ^ (2 * N) :=
      pow_le_pow_left₀ (le_of_lt (Real.cosh_pos _)) (cosh_le_exp_half_sq _) (2 * N)
    have h2 : Real.exp ((t * α k) ^ 2 / 2) ^ (2 * N) = Real.exp ((N : ℝ) * t ^ 2 * α k ^ 2) := by
      rw [← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
    have ha2 : α k ^ 2 ≤ C ^ 2 / (M : ℝ) := by
      have hsq := pow_le_pow_left₀ (abs_nonneg _) (hα k) 2
      rw [sq_abs, div_pow, Real.sq_sqrt (le_of_lt hMpos)] at hsq
      exact hsq
    have h3 : Real.exp ((N : ℝ) * t ^ 2 * α k ^ 2) ≤
        Real.exp ((N : ℝ) * t ^ 2 * (C ^ 2 / (M : ℝ))) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ha2 (by positivity))
    linarith
  calc
    (∏ k : Fin M, Real.cosh (t * α k) ^ (2 * N))
      ≤ ∏ _k : Fin M, Real.exp ((N : ℝ) * t ^ 2 * (C ^ 2 / (M : ℝ))) := by
        gcongr with k _
        exact hterm k
    _ = Real.exp (∑ _k : Fin M, (N : ℝ) * t ^ 2 * (C ^ 2 / (M : ℝ))) := by
        rw [Real.exp_sum]
    _ = Real.exp ((M : ℝ) * ((N : ℝ) * t ^ 2 * (C ^ 2 / (M : ℝ)))) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ = Real.exp (t ^ 2 * (N : ℝ) * C ^ 2) := by
        congr 1
        field_simp [ne_of_gt hMpos]

/-- Source: barton_etheridge_veber2017, secs. 2, 3. -/
theorem founder_alleleDiff_sq_uncorr {N' M : ℕ} (u : Fin N') {k l : Fin M} (hkl : k ≠ l) :
    (∫ ω,
      ((alleleDiff (founderParent1 ω u) k ^ 2 + alleleDiff (founderParent2 ω u) k ^ 2) -
        ∫ ω', (alleleDiff (founderParent1 ω' u) k ^ 2 + alleleDiff (founderParent2 ω' u) k ^ 2)
          ∂(founderLaw (2 * N') M)) *
      ((alleleDiff (founderParent1 ω u) l ^ 2 + alleleDiff (founderParent2 ω u) l ^ 2) -
        ∫ ω', (alleleDiff (founderParent1 ω' u) l ^ 2 + alleleDiff (founderParent2 ω' u) l ^ 2)
          ∂(founderLaw (2 * N') M))
      ∂(founderLaw (2 * N') M)) = 0 := by
  rw [founderLaw_eq_pi]
  let ν : Measure (Fin (2 * N') → Bool × Bool) :=
    (PMF.uniformOfFintype (Fin (2 * N') → Bool × Bool)).toMeasure
  let f : Fin M → (Fin (2 * N') → Bool × Bool) → ℝ := fun _ x =>
    (boolToSign (x ⟨2 * u.val, by omega⟩).1 - boolToSign (x ⟨2 * u.val, by omega⟩).2) ^ 2 +
      (boolToSign (x ⟨2 * u.val + 1, by omega⟩).1 -
        boolToSign (x ⟨2 * u.val + 1, by omega⟩).2) ^ 2
  exact pi_coord_cov_eq_zero ν f
    (fun _ => (measurable_of_finite _).aestronglyMeasurable)
    (fun _ => integrable_of_finite _) hkl

private theorem founder_eval_coord_integral {N M : ℕ} (k : Fin M) (i : Fin N)
    (g : Bool × Bool → ℝ) :
    (∫ ω, g (ω k i) ∂(founderLaw N M)) =
      ∫ p, g p ∂(PMF.uniformOfFintype (Bool × Bool)).toMeasure := by
  rw [founderLaw_eq_pi]
  have hmp1 := measurePreserving_eval
    (fun _ : Fin M => (PMF.uniformOfFintype (Fin N → Bool × Bool)).toMeasure) k
  have h1 : (∫ ω : DiploidFounderSpace N M, g (ω k i)
      ∂(Measure.pi fun _ : Fin M => (PMF.uniformOfFintype (Fin N → Bool × Bool)).toMeasure)) =
      ∫ x : Fin N → Bool × Bool, g (x i)
        ∂(PMF.uniformOfFintype (Fin N → Bool × Bool)).toMeasure := by
    conv_rhs => rw [← hmp1.map_eq]
    rw [integral_map (measurable_pi_apply k).aemeasurable
      (measurable_of_finite _).aestronglyMeasurable]
  rw [h1, uniformOfFintype_toMeasure_pi]
  have hmp2 := measurePreserving_eval
    (fun _ : Fin N => (PMF.uniformOfFintype (Bool × Bool)).toMeasure) i
  conv_rhs => rw [← hmp2.map_eq]
  rw [integral_map (measurable_pi_apply i).aemeasurable
    (measurable_of_finite _).aestronglyMeasurable]

/-- Source: barton_etheridge_veber2017, sec. 2. -/
theorem founder_alleleDiff_sq_mean {N M : ℕ} (u : Fin N) (k : Fin M) :
    (∫ ω, alleleDiff (founderGenotype ω u) k ^ 2 ∂(founderLaw N M)) = 2 := by
  have h := founder_eval_coord_integral (N := N) (M := M) k u
    (fun p => (boolToSign p.1 - boolToSign p.2) ^ 2)
  change (∫ ω, (boolToSign (ω k u).1 - boolToSign (ω k u).2) ^ 2 ∂(founderLaw N M)) = 2
  rw [h, integral_uniform_bool_prod]
  norm_num [boolToSign]

/-- Source: barton_etheridge_veber2017, sec. 2. -/
theorem founder_condSegVar_mean {N' M : ℕ} (α : Fin M → ℝ) (u : Fin N') :
    (1 / 4 : ℝ) * ∑ k : Fin M,
      α k ^ 2 * (∫ ω, (alleleDiff (founderParent1 ω u) k ^ 2 +
          alleleDiff (founderParent2 ω u) k ^ 2) ∂(founderLaw (2 * N') M)) =
      ∑ k : Fin M, α k ^ 2 := by
  have hk : ∀ k : Fin M,
      (∫ ω, (alleleDiff (founderParent1 ω u) k ^ 2 +
          alleleDiff (founderParent2 ω u) k ^ 2) ∂(founderLaw (2 * N') M)) = 4 := fun k => by
    rw [integral_add (integrable_of_finite _) (integrable_of_finite _)]
    unfold founderParent1 founderParent2
    rw [founder_alleleDiff_sq_mean, founder_alleleDiff_sq_mean]
    norm_num
  simp_rw [hk]
  rw [← Finset.sum_mul]
  ring

private theorem tendsto_zero_of_le_div_sqrt {f : ℕ → ℝ} {K : ℝ}
    (hnn : ∀ M, 1 ≤ M → 0 ≤ f M) (hle : ∀ M, 1 ≤ M → f M ≤ K / Real.sqrt M) :
    Tendsto f atTop (𝓝 0) := by
  have hsqrt : Tendsto (fun M : ℕ => Real.sqrt (M : ℝ)) atTop atTop := by
    rw [Filter.tendsto_atTop]
    intro b
    refine Filter.eventually_atTop.mpr ⟨Nat.ceil (max b 0 ^ 2), fun M hM => ?_⟩
    have h1 : max b 0 ^ 2 ≤ (M : ℝ) := le_trans (Nat.le_ceil _) (Nat.cast_le.mpr hM)
    have h2 : max b 0 ≤ Real.sqrt (M : ℝ) := by
      have := Real.sqrt_le_sqrt h1
      rwa [Real.sqrt_sq (le_max_right b 0)] at this
    exact le_trans (le_max_left b 0) h2
  have hrhs : Tendsto (fun M : ℕ => K / Real.sqrt (M : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hsqrt
  exact squeeze_zero'
    (Filter.eventually_atTop.mpr ⟨1, fun M hM => hnn M hM⟩)
    (Filter.eventually_atTop.mpr ⟨1, fun M hM => hle M hM⟩)
    hrhs

/-- Source: barton_etheridge_veber2017, Thm 1, sec. 5. -/
theorem bev_concrete_directional_tendsto_zero {N' : ℕ}
    (α : (M : ℕ) → Fin M → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hα : ∀ M, 1 ≤ M → ∀ k : Fin M, |α M k| ≤ C / Real.sqrt M)
    (β : ℝ) (t : Fin N' → ℝ) :
    Tendsto (fun M =>
      ∫ ω, ‖jointSegCharFun (α M) (founderParent1 ω) (founderParent2 ω) t -
          multiGaussCharFun (fun _ => ∑ k, α M k ^ 2) t‖
        ∂(selectionTilt (founderLaw (2 * N') M)
          (fun ω => directionalWeight β (fun i => traitValue (α M) (founderGenotype ω i)))))
      atTop (𝓝 0) := by
  set σ_sg : ℝ := 2 * Real.sqrt (N' : ℝ) * C
  have hσ2 : σ_sg ^ 2 = 4 * (N' : ℝ) * C ^ 2 := by
    dsimp only [σ_sg]
    rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg N')]
    ring
  set K : ℝ := (∑ u : Fin N', t u ^ 4) * C ^ 4 * (2 : ℝ) ^ 4 / 64 +
    (1 / 2 : ℝ) * (∑ u : Fin N', t u ^ 2) *
      Real.exp ((3 / 2 : ℝ) * β ^ 2 * σ_sg ^ 2) * (C ^ 2 * (2 : ℝ) ^ 2 / 2)
  refine tendsto_zero_of_le_div_sqrt (K := K)
    (fun M _ => integral_nonneg fun _ => norm_nonneg _) (fun M hM => ?_)
  have hSG_upper :
      (∫ ω, Real.exp (2 * β * ∑ i : Fin (2 * N'), traitValue (α M) (founderGenotype ω i))
        ∂(founderLaw (2 * N') M)) ≤ Real.exp (2 * β ^ 2 * σ_sg ^ 2) := by
    have h := founder_trait_mgf_le_exp (N := 2 * N') hM (α M) hC (hα M hM) (2 * β)
    refine le_trans h (le_of_eq ?_)
    congr 1
    rw [hσ2]
    push_cast
    ring
  have hSG_neg :
      (∫ ω, Real.exp (-β * ∑ i : Fin (2 * N'), traitValue (α M) (founderGenotype ω i))
        ∂(founderLaw (2 * N') M)) ≤ Real.exp (β ^ 2 * σ_sg ^ 2 / 2) := by
    have h := founder_trait_mgf_le_exp (N := 2 * N') hM (α M) hC (hα M hM) (-β)
    refine le_trans h (le_of_eq ?_)
    congr 1
    rw [hσ2]
    push_cast
    ring
  have hbound := bev_directional_selection (N := 2 * N') (N' := N') (M := M) hM
    (μ := founderLaw (2 * N') M) (α M)
    (fun ω => founderParent1 ω) (fun ω => founderParent2 ω)
    (fun ω i => traitValue (α M) (founderGenotype ω i))
    (measurable_of_finite _) (β := β) (σ_sg := σ_sg)
    (memLp_two_of_finite _) (integrable_of_finite _) hSG_upper hSG_neg
    (fun _ => ∑ k, α M k ^ 2) (fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    hC (by norm_num : (0 : ℝ) ≤ 2) (hα M hM)
    (fun ω u k => founderGenotype_alleleDiff_le ω ⟨2 * u.val, by omega⟩ k)
    (fun ω u k => founderGenotype_alleleDiff_le ω ⟨2 * u.val + 1, by omega⟩ k)
    (fun _ _ => (measurable_of_finite _).aestronglyMeasurable)
    (fun u => founder_condSegVar_mean (α M) u)
    (fun u _ _ hkl => founder_alleleDiff_sq_uncorr u hkl) t
  refine le_trans hbound (le_of_eq ?_)
  dsimp only [K]
  ring

private theorem founder_trait_mean_zero {N M : ℕ} (α : Fin M → ℝ) (i : Fin N) :
    (∫ ω, traitValue α (founderGenotype ω i) ∂(founderLaw N M)) = 0 := by
  unfold traitValue founderGenotype
  rw [integral_finsetSum _ fun _ _ => integrable_of_finite _]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [integral_const_mul,
    founder_eval_coord_integral (N := N) (M := M) k i (fun p => boolToSign p.1 + boolToSign p.2),
    integral_uniform_bool_prod]
  norm_num [boolToSign]

private theorem founder_trait_sq_mean {N M : ℕ} (α : Fin M → ℝ) (i : Fin N) :
    (∫ ω, traitValue α (founderGenotype ω i) ^ 2 ∂(founderLaw N M)) =
      2 * ∑ k : Fin M, α k ^ 2 := by
  set X : Fin M → DiploidFounderSpace N M → ℝ :=
    fun k ω => α k * (boolToSign (ω k i).1 + boolToSign (ω k i).2)
  have hX_zero : ∀ k : Fin M, (∫ ω, X k ω ∂(founderLaw N M)) = 0 := fun k => by
    dsimp only [X]
    rw [integral_const_mul,
      founder_eval_coord_integral (N := N) (M := M) k i (fun p => boolToSign p.1 + boolToSign p.2),
      integral_uniform_bool_prod]
    norm_num [boolToSign]
  have hsq : (fun ω => traitValue α (founderGenotype ω i) ^ 2) =
      fun ω => ∑ k : Fin M, ∑ l : Fin M, X k ω * X l ω := by
    funext ω
    unfold traitValue founderGenotype
    rw [sq, Finset.sum_mul_sum]
  rw [hsq, integral_finsetSum _ fun _ _ => integrable_of_finite _]
  have hrow : ∀ k : Fin M,
      (∫ ω, (∑ l : Fin M, X k ω * X l ω) ∂(founderLaw N M)) = 2 * α k ^ 2 := fun k => by
    rw [integral_finsetSum _ fun _ _ => integrable_of_finite _]
    rw [Finset.sum_eq_single k]
    · have hsq_k : (fun ω => X k ω * X k ω) =
          fun ω => α k ^ 2 * (boolToSign (ω k i).1 + boolToSign (ω k i).2) ^ 2 := by
        funext ω; dsimp only [X]; ring
      rw [hsq_k, integral_const_mul,
        founder_eval_coord_integral (N := N) (M := M) k i
          (fun p => (boolToSign p.1 + boolToSign p.2) ^ 2),
        integral_uniform_bool_prod]
      norm_num [boolToSign]
      ring
    · intro l _ hlk
      have hcov := pi_coord_cov_eq_zero
        (ν := (PMF.uniformOfFintype (Fin N → Bool × Bool)).toMeasure)
        (fun j x => α j * (boolToSign (x i).1 + boolToSign (x i).2))
        (fun _ => (measurable_of_finite _).aestronglyMeasurable)
        (fun _ => integrable_of_finite _) hlk.symm
      rw [← founderLaw_eq_pi] at hcov
      simpa only [X, hX_zero k, hX_zero l, sub_zero] using hcov
    · intro hk; exact (hk (Finset.mem_univ k)).elim
  simp_rw [hrow, ← Finset.mul_sum]

/-- Source: barton_etheridge_veber2017, sec. 5. -/
theorem founder_stabilizingWeight_mean_ge {N M : ℕ} (hM : 1 ≤ M) (α : Fin M → ℝ)
    {C γ : ℝ} (_hC : 0 ≤ C) (hγ : 0 ≤ γ) (hα : ∀ k, |α k| ≤ C / Real.sqrt M) (θ : ℝ) :
    Real.exp (-γ * (N : ℝ) * (2 * C ^ 2 + θ ^ 2)) ≤
      ∫ ω, stabilizingWeight γ θ (fun i => traitValue α (founderGenotype ω i))
        ∂(founderLaw N M) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  set h : DiploidFounderSpace N M → ℝ :=
    fun ω => -γ * ∑ i : Fin N, (traitValue α (founderGenotype ω i) - θ) ^ 2
  set m : ℝ := ∫ ω, h ω ∂(founderLaw N M)
  have hjensen : Real.exp m ≤ ∫ ω, Real.exp (h ω) ∂(founderLaw N M) := by
    have hpt : ∀ ω, Real.exp m * (1 + (h ω - m)) ≤ Real.exp (h ω) := fun ω => by
      have h1 := Real.add_one_le_exp (h ω - m)
      have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt (Real.exp_pos m))
      rw [← Real.exp_add, add_sub_cancel] at h2
      linarith
    have hint := integral_mono (integrable_of_finite (μ := founderLaw N M) _)
      (integrable_of_finite (μ := founderLaw N M) _) hpt
    rw [integral_const_mul, integral_add (integrable_const _)
        (integrable_of_finite (μ := founderLaw N M) _),
      integral_sub (integrable_of_finite (μ := founderLaw N M) _) (integrable_const _),
      integral_const, integral_const, probReal_univ, one_smul, smul_eq_mul, one_mul] at hint
    have hlin : Real.exp m * (1 + (m - m)) = Real.exp m := by ring
    simpa only [m, hlin] using hint
  have hsum_α : ∑ k : Fin M, α k ^ 2 ≤ C ^ 2 := by
    have hk : ∀ k : Fin M, α k ^ 2 ≤ C ^ 2 / (M : ℝ) := fun k => by
      have hsq := pow_le_pow_left₀ (abs_nonneg _) (hα k) 2
      rw [sq_abs, div_pow, Real.sq_sqrt (le_of_lt hMpos)] at hsq
      exact hsq
    calc
      ∑ k : Fin M, α k ^ 2 ≤ ∑ _k : Fin M, C ^ 2 / (M : ℝ) :=
        Finset.sum_le_sum fun k _ => hk k
      _ = (M : ℝ) * (C ^ 2 / (M : ℝ)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = C ^ 2 := by field_simp [ne_of_gt hMpos]
  have hterm : ∀ i : Fin N,
      (∫ ω, (traitValue α (founderGenotype ω i) - θ) ^ 2 ∂(founderLaw N M)) ≤
        2 * C ^ 2 + θ ^ 2 := fun i => by
    have hexp : (fun ω => (traitValue α (founderGenotype ω i) - θ) ^ 2) =
        fun ω => traitValue α (founderGenotype ω i) ^ 2 -
          2 * θ * traitValue α (founderGenotype ω i) + θ ^ 2 := by
      funext ω; ring
    rw [hexp, integral_add (integrable_of_finite (μ := founderLaw N M) _)
        (integrable_const _),
      integral_sub (integrable_of_finite (μ := founderLaw N M) _)
        (integrable_of_finite (μ := founderLaw N M) _),
      integral_const_mul, integral_const, probReal_univ, smul_eq_mul, one_mul,
      founder_trait_sq_mean, founder_trait_mean_zero]
    linarith
  have hm_ge : -γ * (N : ℝ) * (2 * C ^ 2 + θ ^ 2) ≤ m := by
    dsimp only [m, h]
    rw [integral_const_mul, integral_finsetSum _ fun _ _ => integrable_of_finite _]
    have hsum_le : (∑ i : Fin N,
        ∫ ω, (traitValue α (founderGenotype ω i) - θ) ^ 2 ∂(founderLaw N M)) ≤
        (N : ℝ) * (2 * C ^ 2 + θ ^ 2) := by
      calc
        ∑ i : Fin N, ∫ ω, (traitValue α (founderGenotype ω i) - θ) ^ 2 ∂(founderLaw N M)
          ≤ ∑ _i : Fin N, (2 * C ^ 2 + θ ^ 2) := Finset.sum_le_sum fun i _ => hterm i
        _ = (N : ℝ) * (2 * C ^ 2 + θ ^ 2) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    nlinarith
  exact le_trans (Real.exp_le_exp.mpr hm_ge) hjensen

/-- Source: barton_etheridge_veber2017, Thm 1, sec. 5. -/
theorem bev_concrete_stabilizing_tendsto_zero {N' : ℕ}
    (α : (M : ℕ) → Fin M → ℝ) {C γ : ℝ} (hC : 0 ≤ C) (hγ : 0 ≤ γ)
    (hα : ∀ M, 1 ≤ M → ∀ k : Fin M, |α M k| ≤ C / Real.sqrt M)
    (θ : ℝ) (t : Fin N' → ℝ) :
    Tendsto (fun M =>
      ∫ ω, ‖jointSegCharFun (α M) (founderParent1 ω) (founderParent2 ω) t -
          multiGaussCharFun (fun _ => ∑ k, α M k ^ 2) t‖
        ∂(selectionTilt (founderLaw (2 * N') M)
          (fun ω => stabilizingWeight γ θ (fun i => traitValue (α M) (founderGenotype ω i)))))
      atTop (𝓝 0) := by
  set E_lo : ℝ := Real.exp (-γ * (2 * N' : ℝ) * (2 * C ^ 2 + θ ^ 2))
  set K : ℝ := (∑ u : Fin N', t u ^ 4) * C ^ 4 * (2 : ℝ) ^ 4 / 64 +
    (1 / 2 : ℝ) * (∑ u : Fin N', t u ^ 2) * E_lo⁻¹ * (C ^ 2 * (2 : ℝ) ^ 2 / 2)
  refine tendsto_zero_of_le_div_sqrt (K := K)
    (fun M _ => integral_nonneg fun _ => norm_nonneg _) (fun M hM => ?_)
  have hbound := bev_stabilizing_selection (N := 2 * N') (N' := N') (M := M) hM
    (μ := founderLaw (2 * N') M) (α M)
    (fun ω => founderParent1 ω) (fun ω => founderParent2 ω)
    (fun ω i => traitValue (α M) (founderGenotype ω i))
    (measurable_of_finite _) hγ θ
    (fun _ => ∑ k, α M k ^ 2) (fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    hC (by norm_num : (0 : ℝ) ≤ 2) (hα M hM)
    (fun ω u k => founderGenotype_alleleDiff_le ω ⟨2 * u.val, by omega⟩ k)
    (fun ω u k => founderGenotype_alleleDiff_le ω ⟨2 * u.val + 1, by omega⟩ k)
    (fun _ _ => (measurable_of_finite _).aestronglyMeasurable)
    (fun u => founder_condSegVar_mean (α M) u)
    (fun u _ _ hkl => founder_alleleDiff_sq_uncorr u hkl) t
  have hlo : E_lo ≤ ∫ ω, stabilizingWeight γ θ
      (fun i => traitValue (α M) (founderGenotype ω i)) ∂(founderLaw (2 * N') M) := by
    have h := founder_stabilizingWeight_mean_ge (N := 2 * N') hM (α M) hC hγ (hα M hM) θ
    simpa only [E_lo, Nat.cast_mul, Nat.cast_ofNat] using h
  have hinv : (∫ ω, stabilizingWeight γ θ
      (fun i => traitValue (α M) (founderGenotype ω i)) ∂(founderLaw (2 * N') M))⁻¹ ≤ E_lo⁻¹ :=
    inv_anti₀ (Real.exp_pos _) hlo
  have hsum_nn : 0 ≤ (1 / 2 : ℝ) * ∑ u : Fin N', t u ^ 2 :=
    mul_nonneg (by norm_num) (Finset.sum_nonneg fun u _ => sq_nonneg _)
  have hcb_nn : 0 ≤ C ^ 2 * (2 : ℝ) ^ 2 / (2 * Real.sqrt M) := by positivity
  refine le_trans hbound ?_
  calc
    (∑ u : Fin N', t u ^ 4) * C ^ 4 * (2 : ℝ) ^ 4 / (64 * Real.sqrt M) +
        (1 / 2 : ℝ) * (∑ u : Fin N', t u ^ 2) *
          (∫ ω, stabilizingWeight γ θ
            (fun i => traitValue (α M) (founderGenotype ω i)) ∂(founderLaw (2 * N') M))⁻¹ *
          (C ^ 2 * (2 : ℝ) ^ 2 / (2 * Real.sqrt M))
      ≤ (∑ u : Fin N', t u ^ 4) * C ^ 4 * (2 : ℝ) ^ 4 / (64 * Real.sqrt M) +
          (1 / 2 : ℝ) * (∑ u : Fin N', t u ^ 2) * E_lo⁻¹ *
            (C ^ 2 * (2 : ℝ) ^ 2 / (2 * Real.sqrt M)) := by gcongr
    _ = K / Real.sqrt M := by dsimp only [K]; ring

private def flipFounderEquiv {N M : ℕ} (s : Fin N → Bool) :
    Equiv.Perm (DiploidFounderSpace N M) where
  toFun ω k i := if s i then (!(ω k i).1, !(ω k i).2) else ω k i
  invFun ω k i := if s i then (!(ω k i).1, !(ω k i).2) else ω k i
  left_inv ω := by
    funext k i
    by_cases h : s i <;> simp [h]
  right_inv ω := by
    funext k i
    by_cases h : s i <;> simp [h]

private theorem traitValue_flipFounderEquiv {N M : ℕ} (α : Fin M → ℝ)
    (s : Fin N → Bool) (ω : DiploidFounderSpace N M) (i : Fin N) :
    traitValue α (founderGenotype (flipFounderEquiv s ω) i) =
      if s i then -traitValue α (founderGenotype ω i)
      else traitValue α (founderGenotype ω i) := by
  cases hs : s i
  · simp only [Bool.false_eq_true, ite_false]
    unfold traitValue founderGenotype flipFounderEquiv
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Equiv.coe_fn_mk, hs, Bool.false_eq_true, ite_false]
  · simp only [ite_true]
    unfold traitValue founderGenotype flipFounderEquiv
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Equiv.coe_fn_mk, hs, ite_true, boolToSign]
    cases (ω k i).1 <;> cases (ω k i).2 <;>
      simp only [Bool.not_true, Bool.not_false, ite_true, Bool.false_eq_true, ite_false] <;> ring

/-- Source: barton_etheridge_veber2017, sec. 5. -/
theorem founder_truncation_prob_ge {N M : ℕ} (α : Fin M → ℝ) {τ : ℝ} (hτ : τ ≤ 0) :
    (1 / 2 : ℝ) ^ N ≤
      (founderLaw N M).real {ω | ∀ i : Fin N, τ ≤ traitValue α (founderGenotype ω i)} := by
  classical
  set A : Set (DiploidFounderSpace N M) :=
    {ω | ∀ i : Fin N, 0 ≤ traitValue α (founderGenotype ω i)}
  set B : Set (DiploidFounderSpace N M) :=
    {ω | ∀ i : Fin N, τ ≤ traitValue α (founderGenotype ω i)}
  have hAB : A ⊆ B := fun ω hω i => le_trans hτ (hω i)
  have hreal_A : (founderLaw N M).real A =
      ((Finset.univ.filter (· ∈ A)).card : ℝ) /
        (Fintype.card (DiploidFounderSpace N M) : ℝ) := by
    unfold Measure.real founderLaw
    rw [PMF.toMeasure_apply_fintype, Finset.sum_indicator_eq_sum_filter]
    simp only [PMF.uniformOfFintype_apply, Finset.sum_const, nsmul_eq_mul,
      ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_inv, div_eq_mul_inv]
  have hcard_eq : ∀ s : Fin N → Bool,
      (Finset.univ.filter (fun ω : DiploidFounderSpace N M => flipFounderEquiv s ω ∈ A)).card =
        (Finset.univ.filter (· ∈ A)).card := fun s => by
    have hinv : ∀ ω : DiploidFounderSpace N M, flipFounderEquiv s (flipFounderEquiv s ω) = ω :=
      (flipFounderEquiv (M := M) s).left_inv
    refine Finset.card_bij (fun ω _ => flipFounderEquiv s ω) ?_ ?_ ?_
    · intro ω hω
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω ⊢
      exact hω
    · intro ω₁ _ ω₂ _ heq
      exact (flipFounderEquiv s).injective heq
    · intro ω hω
      refine ⟨flipFounderEquiv s ω, ?_, hinv ω⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω ⊢
      rwa [hinv]
  have hcover : (Finset.univ : Finset (DiploidFounderSpace N M)) ⊆
      Finset.univ.biUnion (fun s : Fin N → Bool =>
        Finset.univ.filter (fun ω => flipFounderEquiv s ω ∈ A)) := by
    intro ω _
    refine Finset.mem_biUnion.mpr ⟨fun i => decide (traitValue α (founderGenotype ω i) < 0),
      Finset.mem_univ _, ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    intro i
    rw [traitValue_flipFounderEquiv]
    by_cases hlt : traitValue α (founderGenotype ω i) < 0
    · simp only [hlt, decide_true, ite_true]; linarith
    · simp only [hlt, decide_false, Bool.false_eq_true, ite_false]; linarith
  have hcard_le : Fintype.card (DiploidFounderSpace N M) ≤
      2 ^ N * (Finset.univ.filter (· ∈ A)).card := by
    calc
      Fintype.card (DiploidFounderSpace N M)
        = (Finset.univ : Finset (DiploidFounderSpace N M)).card := rfl
      _ ≤ (Finset.univ.biUnion (fun s : Fin N → Bool =>
            Finset.univ.filter (fun ω => flipFounderEquiv s ω ∈ A))).card :=
          Finset.card_le_card hcover
      _ ≤ ∑ s : Fin N → Bool,
            (Finset.univ.filter (fun ω => flipFounderEquiv s ω ∈ A)).card :=
          Finset.card_biUnion_le
      _ = ∑ _s : Fin N → Bool, (Finset.univ.filter (· ∈ A)).card := by
          simp_rw [hcard_eq]
      _ = 2 ^ N * (Finset.univ.filter (· ∈ A)).card := by
          simp [Finset.sum_const, Fintype.card_bool, Fintype.card_fin]
  have hA_ge : (1 / 2 : ℝ) ^ N ≤ (founderLaw N M).real A := by
    rw [hreal_A]
    have hcard_pos : (0 : ℝ) < (Fintype.card (DiploidFounderSpace N M) : ℝ) :=
      Nat.cast_pos.mpr Fintype.card_pos
    have hcast : (Fintype.card (DiploidFounderSpace N M) : ℝ) ≤
        (2 : ℝ) ^ N * ((Finset.univ.filter (· ∈ A)).card : ℝ) := by
      exact_mod_cast hcard_le
    rw [one_div, inv_pow, le_div_iff₀ hcard_pos]
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
    have hmul := mul_le_mul_of_nonneg_left hcast (le_of_lt (inv_pos.mpr h2pos))
    rwa [← mul_assoc, inv_mul_cancel₀ (ne_of_gt h2pos), one_mul] at hmul
  exact le_trans hA_ge (measureReal_mono hAB)

/-- Source: barton_etheridge_veber2017, Thm 1, sec. 5. -/
theorem bev_concrete_truncation_tendsto_zero {N' : ℕ}
    (α : (M : ℕ) → Fin M → ℝ) {C τ : ℝ} (hC : 0 ≤ C) (hτ : τ ≤ 0)
    (hα : ∀ M, 1 ≤ M → ∀ k : Fin M, |α M k| ≤ C / Real.sqrt M)
    (t : Fin N' → ℝ) :
    Tendsto (fun M =>
      ∫ ω, ‖jointSegCharFun (α M) (founderParent1 ω) (founderParent2 ω) t -
          multiGaussCharFun (fun _ => ∑ k, α M k ^ 2) t‖
        ∂(selectionTilt (founderLaw (2 * N') M)
          (fun ω => truncationWeight τ (fun i => traitValue (α M) (founderGenotype ω i)))))
      atTop (𝓝 0) := by
  set K : ℝ := (∑ u : Fin N', t u ^ 4) * C ^ 4 * (2 : ℝ) ^ 4 / 64 +
    (1 / 2 : ℝ) * (∑ u : Fin N', t u ^ 2) * (2 : ℝ) ^ N' * (C ^ 2 * (2 : ℝ) ^ 2 / 2)
  refine tendsto_zero_of_le_div_sqrt (K := K)
    (fun M _ => integral_nonneg fun _ => norm_nonneg _) (fun M hM => ?_)
  have hprob : (1 / 2 : ℝ) ^ (2 * N') ≤
      (founderLaw (2 * N') M).real
        {ω | ∀ i : Fin (2 * N'), τ ≤ traitValue (α M) (founderGenotype ω i)} :=
    founder_truncation_prob_ge (α M) hτ
  have hpass : 0 < (founderLaw (2 * N') M).real
      {ω | ∀ i : Fin (2 * N'), τ ≤ traitValue (α M) (founderGenotype ω i)} :=
    lt_of_lt_of_le (by positivity) hprob
  have hbound := bev_truncation_selection (N := 2 * N') (N' := N') (M := M) hM
    (μ := founderLaw (2 * N') M) (α M)
    (fun ω => founderParent1 ω) (fun ω => founderParent2 ω)
    (fun ω i => traitValue (α M) (founderGenotype ω i))
    (measurable_of_finite _) τ hpass
    (fun _ => ∑ k, α M k ^ 2) (fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    hC (by norm_num : (0 : ℝ) ≤ 2) (hα M hM)
    (fun ω u k => founderGenotype_alleleDiff_le ω ⟨2 * u.val, by omega⟩ k)
    (fun ω u k => founderGenotype_alleleDiff_le ω ⟨2 * u.val + 1, by omega⟩ k)
    (fun _ _ => (measurable_of_finite _).aestronglyMeasurable)
    (fun u => founder_condSegVar_mean (α M) u)
    (fun u _ _ hkl => founder_alleleDiff_sq_uncorr u hkl) t
  have hsqrt_ge : (1 / 2 : ℝ) ^ N' ≤ Real.sqrt ((founderLaw (2 * N') M).real
      {ω | ∀ i : Fin (2 * N'), τ ≤ traitValue (α M) (founderGenotype ω i)}) := by
    have h1 := Real.sqrt_le_sqrt hprob
    have h2 : Real.sqrt ((1 / 2 : ℝ) ^ (2 * N')) = (1 / 2 : ℝ) ^ N' := by
      rw [show (2 * N' : ℕ) = N' * 2 by ring, pow_mul, Real.sqrt_sq (by positivity)]
    linarith
  have hinv_le : (Real.sqrt ((founderLaw (2 * N') M).real
      {ω | ∀ i : Fin (2 * N'), τ ≤ traitValue (α M) (founderGenotype ω i)}))⁻¹ ≤
      (2 : ℝ) ^ N' := by
    have h1 := inv_anti₀ (by positivity : (0 : ℝ) < (1 / 2 : ℝ) ^ N') hsqrt_ge
    have h2 : ((1 / 2 : ℝ) ^ N')⁻¹ = (2 : ℝ) ^ N' := by
      rw [one_div, inv_pow, inv_inv]
    linarith
  have hsum_nn : 0 ≤ (1 / 2 : ℝ) * ∑ u : Fin N', t u ^ 2 :=
    mul_nonneg (by norm_num) (Finset.sum_nonneg fun u _ => sq_nonneg _)
  have hcb_nn : 0 ≤ C ^ 2 * (2 : ℝ) ^ 2 / (2 * Real.sqrt M) := by positivity
  refine le_trans hbound ?_
  calc
    (∑ u : Fin N', t u ^ 4) * C ^ 4 * (2 : ℝ) ^ 4 / (64 * Real.sqrt M) +
        (1 / 2 : ℝ) * (∑ u : Fin N', t u ^ 2) *
          (Real.sqrt ((founderLaw (2 * N') M).real
            {ω | ∀ i : Fin (2 * N'), τ ≤ traitValue (α M) (founderGenotype ω i)}))⁻¹ *
          (C ^ 2 * (2 : ℝ) ^ 2 / (2 * Real.sqrt M))
      ≤ (∑ u : Fin N', t u ^ 4) * C ^ 4 * (2 : ℝ) ^ 4 / (64 * Real.sqrt M) +
          (1 / 2 : ℝ) * (∑ u : Fin N', t u ^ 2) * (2 : ℝ) ^ N' *
            (C ^ 2 * (2 : ℝ) ^ 2 / (2 * Real.sqrt M)) := by gcongr
    _ = K / Real.sqrt M := by dsimp only [K]; ring

end ConcreteMLocusInstantiations

section MultiGenMendelianTransmission

/-- Source: barton_etheridge_veber2017, sec. 4. -/
abbrev SingleLocusPedigreeSpace (T N : ℕ) : Type :=
  (Fin N → Bool × Bool) × (Fin T → Fin N → Bool × Bool)

/-- Source: barton_etheridge_veber2017, sec. 4. -/
abbrev MultiLocusPedigreeSpace (T N M : ℕ) : Type :=
  Fin M → SingleLocusPedigreeSpace T N

/-- Source: barton_etheridge_veber2017, sec. 4. -/
noncomputable def pedigreeMendelianLaw (T N M : ℕ) : Measure (MultiLocusPedigreeSpace T N M) :=
  (PMF.uniformOfFintype (MultiLocusPedigreeSpace T N M)).toMeasure

instance pedigreeMendelianLaw_isProbabilityMeasure (T N M : ℕ) :
    IsProbabilityMeasure (pedigreeMendelianLaw T N M) := by
  unfold pedigreeMendelianLaw
  infer_instance

/-- Source: barton_etheridge_veber2017, sec. 4. -/
theorem pedigreeMendelianLaw_eq_pi (T N M : ℕ) :
    pedigreeMendelianLaw T N M =
      Measure.pi
        (fun _ : Fin M => (PMF.uniformOfFintype (SingleLocusPedigreeSpace T N)).toMeasure) :=
  uniformOfFintype_toMeasure_pi

/-- Source: barton_etheridge_veber2017, sec. 4. -/
def pedigreeAllele {T N : ℕ} (par : Fin T → Fin N → Fin N × Fin N) :
    (g : ℕ) → SingleLocusPedigreeSpace T N → Fin N → Bool × Bool
  | 0, s => s.1
  | g + 1, s =>
    if h : g < T then
      fun u =>
        let prev := pedigreeAllele par g s
        let p := par ⟨g, h⟩ u
        (if (s.2 ⟨g, h⟩ u).1 then (prev p.1).1 else (prev p.1).2,
         if (s.2 ⟨g, h⟩ u).2 then (prev p.2).1 else (prev p.2).2)
    else
      pedigreeAllele par g s

/-- Source: barton_etheridge_veber2017, sec. 4. -/
def pedigreeGenotype {T N M : ℕ} (par : Fin T → Fin N → Fin N × Fin N)
    (g : ℕ) (ω : MultiLocusPedigreeSpace T N M) (u : Fin N) : DiploidGenotype M :=
  fun k =>
    let a := pedigreeAllele par g (ω k) u
    (boolToSign a.1, boolToSign a.2)

/-- Source: barton_etheridge_veber2017, sec. 4. -/
theorem pedigreeGenotype_alleleDiff_le {T N M : ℕ} (par : Fin T → Fin N → Fin N × Fin N)
    (g : ℕ) (ω : MultiLocusPedigreeSpace T N M) (u : Fin N) (k : Fin M) :
    |alleleDiff (pedigreeGenotype par g ω u) k| ≤ 2 := by
  unfold alleleDiff pedigreeGenotype
  dsimp only
  unfold boolToSign
  cases (pedigreeAllele par g (ω k) u).1 <;> cases (pedigreeAllele par g (ω k) u).2 <;> norm_num

/-- Source: barton_etheridge_veber2017, sec. 4. -/
theorem pedigreeGenotype_succ_eq_offspringGenotype {T N M : ℕ}
    (par : Fin T → Fin N → Fin N × Fin N) {g : ℕ} (hg : g < T)
    (ω : MultiLocusPedigreeSpace T N M) (u : Fin N) :
    pedigreeGenotype par (g + 1) ω u =
      offspringGenotype
        (pedigreeGenotype par g ω (par ⟨g, hg⟩ u).1)
        (pedigreeGenotype par g ω (par ⟨g, hg⟩ u).2)
        (fun k => ((ω k).2 ⟨g, hg⟩ u).1, fun k => ((ω k).2 ⟨g, hg⟩ u).2) := by
  funext k
  unfold pedigreeGenotype offspringGenotype
  dsimp only
  conv_lhs => unfold pedigreeAllele
  simp only [hg, dite_true]
  exact Prod.ext (apply_ite boolToSign _ _ _) (apply_ite boolToSign _ _ _)

/-- Source: barton_etheridge_veber2017, sec. 4. -/
theorem pedigree_mendelian_huncorr {T N M : ℕ} (par : Fin T → Fin N → Fin N × Fin N)
    (g : Fin T) (u₁ u₂ : Fin N) {k l : Fin M} (hkl : k ≠ l) :
    (∫ ω,
      ((alleleDiff (pedigreeGenotype par g.val ω u₁) k ^ 2 +
          alleleDiff (pedigreeGenotype par g.val ω u₂) k ^ 2) -
        ∫ ω', (alleleDiff (pedigreeGenotype par g.val ω' u₁) k ^ 2 +
            alleleDiff (pedigreeGenotype par g.val ω' u₂) k ^ 2)
          ∂(pedigreeMendelianLaw T N M)) *
      ((alleleDiff (pedigreeGenotype par g.val ω u₁) l ^ 2 +
          alleleDiff (pedigreeGenotype par g.val ω u₂) l ^ 2) -
        ∫ ω', (alleleDiff (pedigreeGenotype par g.val ω' u₁) l ^ 2 +
            alleleDiff (pedigreeGenotype par g.val ω' u₂) l ^ 2)
          ∂(pedigreeMendelianLaw T N M))
      ∂(pedigreeMendelianLaw T N M)) = 0 := by
  rw [pedigreeMendelianLaw_eq_pi]
  let ν : Measure (SingleLocusPedigreeSpace T N) :=
    (PMF.uniformOfFintype (SingleLocusPedigreeSpace T N)).toMeasure
  let f : Fin M → SingleLocusPedigreeSpace T N → ℝ := fun _ s =>
    (boolToSign (pedigreeAllele par g.val s u₁).1 -
        boolToSign (pedigreeAllele par g.val s u₁).2) ^ 2 +
      (boolToSign (pedigreeAllele par g.val s u₂).1 -
        boolToSign (pedigreeAllele par g.val s u₂).2) ^ 2
  exact pi_coord_cov_eq_zero ν f
    (fun _ => (measurable_of_finite _).aestronglyMeasurable)
    (fun _ => integrable_of_finite _) hkl

/-- Source: barton_etheridge_veber2017, sec. 4. -/
noncomputable def pedigreeSegVar {T N M : ℕ} (α : Fin M → ℝ)
    (par : Fin T → Fin N → Fin N × Fin N) (g : Fin T) (u₁ u₂ : Fin N) : ℝ :=
  (1 / 4 : ℝ) * ∑ k : Fin M, α k ^ 2 *
    ∫ ω, (alleleDiff (pedigreeGenotype par g.val ω u₁) k ^ 2 +
      alleleDiff (pedigreeGenotype par g.val ω u₂) k ^ 2) ∂(pedigreeMendelianLaw T N M)

/-- Source: barton_etheridge_veber2017, Thm 1, sec. 4. -/
theorem bev_multigen_mendelian_selection_charFun {T N N' M : ℕ} (hM : 1 ≤ M)
    (α : Fin M → ℝ) (par : Fin T → Fin N → Fin N × Fin N)
    (p₁ p₂ : Fin T → Fin N' → Fin N)
    (W : Fin T → (Fin N → ℝ) → ℝ)
    {C : ℝ} (hC : 0 ≤ C) (hα : ∀ k, |α k| ≤ C / Real.sqrt M)
    (hW_nn : ∀ ω, 0 ≤ cumSelectionWeight W
      (fun g ω i => traitValue α (pedigreeGenotype par g.val ω i)) ω)
    (hW_pos : 0 < ∫ ω, cumSelectionWeight W
      (fun g ω i => traitValue α (pedigreeGenotype par g.val ω i)) ω
      ∂(pedigreeMendelianLaw T N M))
    (t : Fin T → Fin N' → ℝ) :
    (∑ g : Fin T,
      ∫ ω, ‖jointSegCharFun α
            (fun u => pedigreeGenotype par g.val ω (p₁ g u))
            (fun u => pedigreeGenotype par g.val ω (p₂ g u)) (t g) -
          multiGaussCharFun (fun u => pedigreeSegVar α par g (p₁ g u) (p₂ g u)) (t g)‖
        ∂(multiGenTilt (pedigreeMendelianLaw T N M) W
          (fun g ω i => traitValue α (pedigreeGenotype par g.val ω i)))) ≤
      ∑ g : Fin T,
        ((∑ u : Fin N', t g u ^ 4) * C ^ 4 * (2 : ℝ) ^ 4 / (64 * Real.sqrt M) +
          (1 / 2 : ℝ) * (∑ u : Fin N', t g u ^ 2) *
            (Real.sqrt (∫ ω, cumSelectionWeight W
                (fun g ω i => traitValue α (pedigreeGenotype par g.val ω i)) ω ^ 2
                ∂(pedigreeMendelianLaw T N M)) /
              (∫ ω, cumSelectionWeight W
                (fun g ω i => traitValue α (pedigreeGenotype par g.val ω i)) ω
                ∂(pedigreeMendelianLaw T N M))) *
            (C ^ 2 * (2 : ℝ) ^ 2 / (2 * Real.sqrt M))) := by
  exact bev_multigen_selection_charFun hM (μ := pedigreeMendelianLaw T N M) α
    (fun g ω u => pedigreeGenotype par g.val ω (p₁ g u))
    (fun g ω u => pedigreeGenotype par g.val ω (p₂ g u))
    (fun g ω i => traitValue α (pedigreeGenotype par g.val ω i)) W
    (fun g u => pedigreeSegVar α par g (p₁ g u) (p₂ g u))
    (fun g u => by
      unfold pedigreeSegVar
      exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun k _ =>
        mul_nonneg (sq_nonneg _) (integral_nonneg fun _ => by positivity)))
    hC (by norm_num : (0 : ℝ) ≤ 2) hα
    (fun g ω u k => pedigreeGenotype_alleleDiff_le par g.val ω (p₁ g u) k)
    (fun g ω u k => pedigreeGenotype_alleleDiff_le par g.val ω (p₂ g u) k)
    (fun _ _ _ => (measurable_of_finite _).aestronglyMeasurable)
    (fun _ _ => rfl)
    (fun g u _ _ hkl => pedigree_mendelian_huncorr par g (p₁ g u) (p₂ g u) hkl)
    (measurable_of_finite _).aemeasurable
    (Filter.Eventually.of_forall hW_nn)
    (memLp_two_of_finite _) hW_pos t

/-- Source: barton_etheridge_veber2017, sec. 4; malecot1969, ch. 1. -/
noncomputable def pedigreeKinship {T N : ℕ} (par : Fin T → Fin N → Fin N × Fin N) :
    ℕ → Fin N → Fin N → ℝ
  | 0, u, v => if u = v then (1 / 2 : ℝ) else 0
  | g + 1, u, v =>
    if h : g < T then
      if u = v then
        (1 + pedigreeKinship par g (par ⟨g, h⟩ u).1 (par ⟨g, h⟩ u).2) / 2
      else
        (pedigreeKinship par g (par ⟨g, h⟩ u).1 (par ⟨g, h⟩ v).1 +
          pedigreeKinship par g (par ⟨g, h⟩ u).1 (par ⟨g, h⟩ v).2 +
          pedigreeKinship par g (par ⟨g, h⟩ u).2 (par ⟨g, h⟩ v).1 +
          pedigreeKinship par g (par ⟨g, h⟩ u).2 (par ⟨g, h⟩ v).2) / 4
    else
      pedigreeKinship par g u v

/-- Source: barton_etheridge_veber2017, sec. 4; malecot1969, ch. 1. -/
noncomputable def pedigreeInbreeding {T N : ℕ} (par : Fin T → Fin N → Fin N × Fin N) :
    ℕ → Fin N → ℝ
  | 0, _ => 0
  | g + 1, u =>
    if h : g < T then
      pedigreeKinship par g (par ⟨g, h⟩ u).1 (par ⟨g, h⟩ u).2
    else
      pedigreeInbreeding par g u

/-- Source: barton_etheridge_veber2017, sec. 4; malecot1969, ch. 1. -/
theorem pedigreeKinship_self {T N : ℕ} (par : Fin T → Fin N → Fin N × Fin N)
    (g : ℕ) (u : Fin N) :
    pedigreeKinship par g u u = (1 + pedigreeInbreeding par g u) / 2 := by
  induction g with
  | zero =>
    simp [pedigreeKinship, pedigreeInbreeding]
  | succ g ih =>
    by_cases h : g < T
    · simp [pedigreeKinship, pedigreeInbreeding, h]
    · simp only [pedigreeKinship, pedigreeInbreeding, h, dite_false]
      exact ih

/-- Source: barton_etheridge_veber2017, sec. 4; malecot1969, ch. 1. -/
theorem pedigreeKinship_comm {T N : ℕ} (par : Fin T → Fin N → Fin N × Fin N)
    (g : ℕ) (u v : Fin N) :
    pedigreeKinship par g u v = pedigreeKinship par g v u := by
  induction g generalizing u v with
  | zero =>
    unfold pedigreeKinship
    by_cases huv : u = v
    · subst huv; simp
    · simp [huv, Ne.symm huv]
  | succ g ih =>
    by_cases h : g < T
    · by_cases huv : u = v
      · subst huv; rfl
      · have hvu : v ≠ u := Ne.symm huv
        simp only [pedigreeKinship, h, dite_true, huv, hvu, ite_false]
        rw [ih (par ⟨g, h⟩ u).1 (par ⟨g, h⟩ v).1,
          ih (par ⟨g, h⟩ u).1 (par ⟨g, h⟩ v).2,
          ih (par ⟨g, h⟩ u).2 (par ⟨g, h⟩ v).1,
          ih (par ⟨g, h⟩ u).2 (par ⟨g, h⟩ v).2]
        ring
    · simp only [pedigreeKinship, h, dite_false]
      exact ih u v

/-- Source: barton_etheridge_veber2017, sec. 4. -/
def layeredIdx {T N : ℕ} (g : ℕ) (hg : g ≤ T) (u : Fin N) : Fin ((T + 1) * N) :=
  ⟨g * N + u.val, by
    have h1 : g * N + u.val < (g + 1) * N := by
      rw [Nat.add_mul, one_mul]
      exact Nat.add_lt_add_left u.isLt (g * N)
    exact lt_of_lt_of_le h1 (Nat.mul_le_mul_right N (Nat.succ_le_succ hg))⟩

/-- Source: barton_etheridge_veber2017, sec. 4. -/
def layeredPedigree {T N : ℕ} (par : Fin T → Fin N → Fin N × Fin N) :
    Rhone.Combinatorics.Pedigree ((T + 1) * N) where
  parents idx :=
    if hN : N = 0 then
      none
    else
      match hg : idx.val / N with
      | 0 => none
      | g + 1 =>
        have hNpos : 0 < N := Nat.pos_of_ne_zero hN
        have hg_lt : g < T := by
          have hmul : (g + 1) * N ≤ idx.val := by
            have hdiv : idx.val / N * N ≤ idx.val := Nat.div_mul_le_self idx.val N
            rwa [hg] at hdiv
          have hlt : (g + 1) * N < (T + 1) * N := lt_of_le_of_lt hmul idx.isLt
          exact Nat.lt_of_succ_lt_succ (Nat.lt_of_mul_lt_mul_right hlt)
        let u : Fin N := ⟨idx.val % N, Nat.mod_lt _ hNpos⟩
        let p := par ⟨g, hg_lt⟩ u
        some (layeredIdx g (Nat.le_of_lt hg_lt) p.1, layeredIdx g (Nat.le_of_lt hg_lt) p.2)
  parents_lt idx p hp := by
    by_cases hN : N = 0
    · simp [hN] at hp
    · simp only [hN, dite_false] at hp
      split at hp
      · cases hp
      · next g hg =>
        simp only [Option.some.injEq] at hp
        subst hp
        have hmul : (g + 1) * N ≤ idx.val := by
          have hdiv : idx.val / N * N ≤ idx.val := Nat.div_mul_le_self idx.val N
          rwa [hg] at hdiv
        have hlt_aux : ∀ v : Fin N, g * N + v.val < idx.val := fun v => by
          have h1 : g * N + v.val < (g + 1) * N := by
            rw [Nat.add_mul, one_mul]
            exact Nat.add_lt_add_left v.isLt (g * N)
          exact lt_of_lt_of_le h1 hmul
        exact ⟨Fin.lt_def.mpr (hlt_aux _), Fin.lt_def.mpr (hlt_aux _)⟩

private theorem layeredPedigree_parents_zero {T N : ℕ}
    (par : Fin T → Fin N → Fin N × Fin N) (u : Fin N) :
    (layeredPedigree par).parents (layeredIdx 0 (Nat.zero_le T) u) = none := by
  have hN : N ≠ 0 := Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le _) u.isLt)
  have hdiv : (layeredIdx (T := T) 0 (Nat.zero_le T) u).val / N = 0 := by
    simp only [layeredIdx, zero_mul, zero_add]
    exact Nat.div_eq_of_lt u.isLt
  unfold layeredPedigree
  simp only [hN, dite_false]
  split
  · rfl
  · next g h => rw [hdiv] at h; cases h

private theorem layeredPedigree_parents_succ {T N : ℕ}
    (par : Fin T → Fin N → Fin N × Fin N) {g : ℕ} (hg : g < T) (u : Fin N) :
    (layeredPedigree par).parents (layeredIdx (g + 1) hg u) =
      some (layeredIdx g (Nat.le_of_lt hg) (par ⟨g, hg⟩ u).1,
        layeredIdx g (Nat.le_of_lt hg) (par ⟨g, hg⟩ u).2) := by
  have hNpos : 0 < N := lt_of_le_of_lt (Nat.zero_le _) u.isLt
  have hN : N ≠ 0 := Nat.ne_of_gt hNpos
  have hdiv : (layeredIdx (T := T) (g + 1) hg u).val / N = g + 1 := by
    change ((g + 1) * N + u.val) / N = g + 1
    rw [Nat.mul_comm (g + 1) N, Nat.mul_add_div hNpos, Nat.div_eq_of_lt u.isLt, add_zero]
  have hmod : (layeredIdx (T := T) (g + 1) hg u).val % N = u.val := by
    change ((g + 1) * N + u.val) % N = u.val
    rw [Nat.mul_comm (g + 1) N, Nat.mul_add_mod, Nat.mod_eq_of_lt u.isLt]
  unfold layeredPedigree
  simp only [hN, dite_false]
  split
  · next h => rw [hdiv] at h; cases h
  · next g' h =>
    rw [hdiv] at h
    injection h with hg'
    subst hg'
    have hu : (⟨(layeredIdx (T := T) (g + 1) hg u).val % N, Nat.mod_lt _ hNpos⟩ : Fin N) = u :=
      Fin.ext hmod
    simp only [hu]

private theorem layeredIdx_lt_succ {T N : ℕ} {g : ℕ} (hg : g < T) (u v : Fin N) :
    layeredIdx (T := T) g (Nat.le_of_lt hg) u < layeredIdx (T := T) (g + 1) hg v := by
  refine Fin.lt_def.mpr ?_
  change g * N + u.val < (g + 1) * N + v.val
  have h1 : g * N + u.val < (g + 1) * N := by
    rw [Nat.add_mul, one_mul]
    exact Nat.add_lt_add_left u.isLt (g * N)
  exact lt_of_lt_of_le h1 (Nat.le_add_right _ _)

/-- Source: barton_etheridge_veber2017, sec. 4; malecot1969, ch. 1. -/
theorem pedigreeKinship_eq_layeredPedigree_kinship {T N : ℕ}
    (par : Fin T → Fin N → Fin N × Fin N) {g : ℕ} (hg : g ≤ T) (u v : Fin N) :
    pedigreeKinship par g u v =
      ((layeredPedigree par).kinship (layeredIdx g hg u) (layeredIdx g hg v) : ℝ) := by
  induction g generalizing u v with
  | zero =>
    by_cases huv : u = v
    · subst huv
      simp only [pedigreeKinship, ite_true]
      rw [Rhone.Combinatorics.Pedigree.kinship_self,
        Rhone.Combinatorics.Pedigree.inbreeding_founder _ (layeredPedigree_parents_zero par u)]
      push_cast
      ring
    · simp only [pedigreeKinship, huv, ite_false]
      have hne : layeredIdx (T := T) 0 hg u ≠ layeredIdx (T := T) 0 hg v := by
        intro heq
        apply huv
        apply Fin.ext
        have hval := congrArg Fin.val heq
        simp only [layeredIdx, zero_mul, zero_add] at hval
        exact hval
      rw [Rhone.Combinatorics.Pedigree.kinship_founders _ hne
        (layeredPedigree_parents_zero par u) (layeredPedigree_parents_zero par v)]
      push_cast
      rfl
  | succ g ih =>
    have hg_lt : g < T := hg
    have hg_le : g ≤ T := Nat.le_of_lt hg_lt
    have hlt_step : ∀ a b : Fin N, a < b →
        pedigreeKinship par (g + 1) a b =
          ((layeredPedigree par).kinship (layeredIdx (g + 1) hg a)
            (layeredIdx (g + 1) hg b) : ℝ) := fun a b hab => by
      have hne : a ≠ b := ne_of_lt hab
      have hidx_lt : layeredIdx (T := T) (g + 1) hg a < layeredIdx (T := T) (g + 1) hg b := by
        refine Fin.lt_def.mpr ?_
        change (g + 1) * N + a.val < (g + 1) * N + b.val
        exact Nat.add_lt_add_left (Fin.lt_def.mp hab) _
      have hpa := layeredPedigree_parents_succ par hg_lt a
      have hpb := layeredPedigree_parents_succ par hg_lt b
      rw [Rhone.Combinatorics.Pedigree.kinship_of_lt _ hidx_lt hpb]
      change pedigreeKinship par (g + 1) a b =
        (((layeredPedigree par).kinship (layeredIdx (g + 1) hg a)
            (layeredIdx g hg_le (par ⟨g, hg_lt⟩ b).1) +
          (layeredPedigree par).kinship (layeredIdx (g + 1) hg a)
            (layeredIdx g hg_le (par ⟨g, hg_lt⟩ b).2)) / 2 : ℚ)
      rw [Rhone.Combinatorics.Pedigree.kinship_of_gt _ (layeredIdx_lt_succ hg_lt _ a) hpa,
        Rhone.Combinatorics.Pedigree.kinship_of_gt _ (layeredIdx_lt_succ hg_lt _ a) hpa]
      push_cast
      rw [← ih hg_le (par ⟨g, hg_lt⟩ a).1 (par ⟨g, hg_lt⟩ b).1,
        ← ih hg_le (par ⟨g, hg_lt⟩ a).2 (par ⟨g, hg_lt⟩ b).1,
        ← ih hg_le (par ⟨g, hg_lt⟩ a).1 (par ⟨g, hg_lt⟩ b).2,
        ← ih hg_le (par ⟨g, hg_lt⟩ a).2 (par ⟨g, hg_lt⟩ b).2]
      conv_lhs => simp only [pedigreeKinship, hg_lt, dite_true, hne, ite_false]
      ring
    rcases lt_trichotomy u v with huv | rfl | hvu
    · exact hlt_step u v huv
    · rw [Rhone.Combinatorics.Pedigree.kinship_self,
        Rhone.Combinatorics.Pedigree.inbreeding_of_parents _
          (layeredPedigree_parents_succ par hg_lt u)]
      push_cast
      rw [← ih hg_le (par ⟨g, hg_lt⟩ u).1 (par ⟨g, hg_lt⟩ u).2]
      conv_lhs => simp only [pedigreeKinship, hg_lt, dite_true, ite_true]
    · rw [pedigreeKinship_comm, Rhone.Combinatorics.Pedigree.kinship_comm]
      exact hlt_step v u hvu

/-- Source: barton_etheridge_veber2017, sec. 4; malecot1969, ch. 1. -/
theorem pedigreeInbreeding_eq_layeredPedigree_inbreeding {T N : ℕ}
    (par : Fin T → Fin N → Fin N × Fin N) {g : ℕ} (hg : g ≤ T) (u : Fin N) :
    pedigreeInbreeding par g u =
      ((layeredPedigree par).inbreeding (layeredIdx g hg u) : ℝ) := by
  cases g with
  | zero =>
    rw [Rhone.Combinatorics.Pedigree.inbreeding_founder _ (layeredPedigree_parents_zero par u)]
    simp [pedigreeInbreeding]
  | succ g =>
    have hg_lt : g < T := hg
    rw [Rhone.Combinatorics.Pedigree.inbreeding_of_parents _
      (layeredPedigree_parents_succ par hg_lt u)]
    simp only [pedigreeInbreeding, hg_lt, dite_true]
    exact pedigreeKinship_eq_layeredPedigree_kinship par (Nat.le_of_lt hg_lt) _ _

/-- Source: barton_etheridge_veber2017, sec. 4; malecot1969, ch. 1. -/
theorem pedigreeInbreeding_nonneg {T N : ℕ} (par : Fin T → Fin N → Fin N × Fin N)
    (g : ℕ) (u : Fin N) :
    0 ≤ pedigreeInbreeding par g u := by
  induction g with
  | zero => simp [pedigreeInbreeding]
  | succ g ih =>
    by_cases hg : g < T
    · rw [pedigreeInbreeding_eq_layeredPedigree_inbreeding par hg u]
      exact_mod_cast (layeredPedigree par).inbreeding_nonneg (layeredIdx (g + 1) hg u)
    · simp only [pedigreeInbreeding, hg, dite_false]
      exact ih

/-- Source: barton_etheridge_veber2017, sec. 4; malecot1969, ch. 1. -/
theorem pedigreeInbreeding_le_one {T N : ℕ} (par : Fin T → Fin N → Fin N × Fin N)
    (g : ℕ) (u : Fin N) :
    pedigreeInbreeding par g u ≤ 1 := by
  induction g with
  | zero => simp [pedigreeInbreeding]
  | succ g ih =>
    by_cases hg : g < T
    · rw [pedigreeInbreeding_eq_layeredPedigree_inbreeding par hg u]
      exact_mod_cast (layeredPedigree par).inbreeding_le_one (layeredIdx (g + 1) hg u)
    · simp only [pedigreeInbreeding, hg, dite_false]
      exact ih

private noncomputable def singleLocusPedigreeLaw (T N : ℕ) :
    Measure (SingleLocusPedigreeSpace T N) :=
  (PMF.uniformOfFintype (SingleLocusPedigreeSpace T N)).toMeasure

private instance singleLocusPedigreeLaw_isProb (T N : ℕ) :
    IsProbabilityMeasure (singleLocusPedigreeLaw T N) := by
  unfold singleLocusPedigreeLaw
  infer_instance

private theorem pedigreeMendelian_eval_coord_integral {T N M : ℕ} (k : Fin M)
    (f : SingleLocusPedigreeSpace T N → ℝ) :
    (∫ ω, f (ω k) ∂(pedigreeMendelianLaw T N M)) =
      ∫ s, f s ∂(singleLocusPedigreeLaw T N) := by
  rw [pedigreeMendelianLaw_eq_pi]
  have hmp := measurePreserving_eval
    (fun _ : Fin M => singleLocusPedigreeLaw T N) k
  conv_rhs => rw [← hmp.map_eq]
  exact (integral_map (measurable_pi_apply k).aemeasurable
    (measurable_of_finite _).aestronglyMeasurable).symm

private theorem pedigreeAllele_update_ge {T N : ℕ} (par : Fin T → Fin N → Fin N × Fin N)
    (t₀ : Fin T) (m : Fin N → Bool × Bool) (s : SingleLocusPedigreeSpace T N) :
    ∀ g : ℕ, g ≤ t₀.val →
      pedigreeAllele par g (s.1, Function.update s.2 t₀ m) = pedigreeAllele par g s
  | 0, _ => rfl
  | g + 1, hg => by
    have hlt : g < T := lt_of_lt_of_le (Nat.lt_succ_self g) (le_trans hg (Nat.le_of_lt t₀.isLt))
    have hne : (⟨g, hlt⟩ : Fin T) ≠ t₀ := by
      intro heq
      have hval : g = t₀.val := congrArg Fin.val heq
      omega
    have ih := pedigreeAllele_update_ge par t₀ m s g (Nat.le_of_succ_le hg)
    simp only [pedigreeAllele, hlt, dite_true, ih, Function.update_of_ne hne]

private def swapGenEquiv {T N : ℕ} (t₀ : Fin T) :
    SingleLocusPedigreeSpace T N × (Fin N → Bool × Bool) ≃
      SingleLocusPedigreeSpace T N × (Fin N → Bool × Bool) where
  toFun p := ((p.1.1, Function.update p.1.2 t₀ p.2), p.1.2 t₀)
  invFun p := ((p.1.1, Function.update p.1.2 t₀ p.2), p.1.2 t₀)
  left_inv p := by
    rcases p with ⟨⟨s₁, s₂⟩, m⟩
    exact Prod.ext (Prod.ext rfl (by simp)) (by simp)
  right_inv p := by
    rcases p with ⟨⟨s₁, s₂⟩, m⟩
    exact Prod.ext (Prod.ext rfl (by simp)) (by simp)

private theorem integral_singleLocus_cond_gen {T N : ℕ} (t₀ : Fin T)
    (F : SingleLocusPedigreeSpace T N → (Fin N → Bool × Bool) → ℝ)
    (hF : ∀ s m m', F (s.1, Function.update s.2 t₀ m) m' = F s m') :
    (∫ s, F s (s.2 t₀) ∂(singleLocusPedigreeLaw T N)) =
      ∫ s, (∫ m, F s m ∂(PMF.uniformOfFintype (Fin N → Bool × Bool)).toMeasure)
        ∂(singleLocusPedigreeLaw T N) := by
  unfold singleLocusPedigreeLaw
  rw [PMF.integral_eq_sum, PMF.integral_eq_sum]
  simp only [PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    smul_eq_mul, ← Finset.mul_sum]
  have hinner : ∀ s : SingleLocusPedigreeSpace T N,
      (∫ m, F s m ∂(PMF.uniformOfFintype (Fin N → Bool × Bool)).toMeasure) =
        (Fintype.card (Fin N → Bool × Bool) : ℝ)⁻¹ * ∑ m : Fin N → Bool × Bool, F s m := fun s => by
    rw [PMF.integral_eq_sum]
    simp only [PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      smul_eq_mul, ← Finset.mul_sum]
  simp_rw [hinner, ← Finset.mul_sum]
  have hsum : (∑ s : SingleLocusPedigreeSpace T N, ∑ m : Fin N → Bool × Bool, F s m) =
      (Fintype.card (Fin N → Bool × Bool) : ℝ) *
        ∑ s : SingleLocusPedigreeSpace T N, F s (s.2 t₀) := by
    rw [← Fintype.sum_prod_type',
      ← Equiv.sum_comp (swapGenEquiv t₀) (fun p => F p.1 p.2)]
    have hpt : ∀ p : SingleLocusPedigreeSpace T N × (Fin N → Bool × Bool),
        F (swapGenEquiv t₀ p).1 (swapGenEquiv t₀ p).2 = F p.1 (p.1.2 t₀) := fun p =>
      hF p.1 p.2 (p.1.2 t₀)
    simp_rw [hpt]
    rw [Fintype.sum_prod_type]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
  rw [hsum]
  have hMpos : (Fintype.card (Fin N → Bool × Bool) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt Fintype.card_pos)
  field_simp [hMpos]

private theorem integral_singleLocus_fst {T N : ℕ} (f : (Fin N → Bool × Bool) → ℝ) :
    (∫ s, f s.1 ∂(singleLocusPedigreeLaw T N)) =
      ∫ m, f m ∂(PMF.uniformOfFintype (Fin N → Bool × Bool)).toMeasure := by
  unfold singleLocusPedigreeLaw
  rw [PMF.integral_eq_sum, PMF.integral_eq_sum]
  simp only [PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    smul_eq_mul, ← Finset.mul_sum]
  have hsum : (∑ s : SingleLocusPedigreeSpace T N, f s.1) =
      (Fintype.card (Fin T → Fin N → Bool × Bool) : ℝ) * ∑ m : Fin N → Bool × Bool, f m := by
    rw [Fintype.sum_prod_type]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
  have hcard : (Fintype.card (SingleLocusPedigreeSpace T N) : ℝ) =
      (Fintype.card (Fin N → Bool × Bool) : ℝ) *
        (Fintype.card (Fin T → Fin N → Bool × Bool) : ℝ) := by
    rw [Fintype.card_prod, Nat.cast_mul]
  rw [hsum, hcard]
  have hpos : (Fintype.card (Fin T → Fin N → Bool × Bool) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt Fintype.card_pos)
  field_simp [hpos]

private theorem integral_genMeiosis_eval {N : ℕ} (u : Fin N) (f : Bool × Bool → ℝ) :
    (∫ m, f (m u) ∂(PMF.uniformOfFintype (Fin N → Bool × Bool)).toMeasure) =
      ∫ p, f p ∂(PMF.uniformOfFintype (Bool × Bool)).toMeasure := by
  rw [uniformOfFintype_toMeasure_pi]
  have hmp := measurePreserving_eval
    (fun _ : Fin N => (PMF.uniformOfFintype (Bool × Bool)).toMeasure) u
  conv_rhs => rw [← hmp.map_eq]
  exact (integral_map (measurable_pi_apply u).aemeasurable
    (measurable_of_finite _).aestronglyMeasurable).symm

private theorem integral_genMeiosis_mul_ne {N : ℕ} {u v : Fin N} (huv : u ≠ v)
    (f g : Bool × Bool → ℝ) :
    (∫ m, f (m u) * g (m v) ∂(PMF.uniformOfFintype (Fin N → Bool × Bool)).toMeasure) =
      (∫ p, f p ∂(PMF.uniformOfFintype (Bool × Bool)).toMeasure) *
        (∫ p, g p ∂(PMF.uniformOfFintype (Bool × Bool)).toMeasure) := by
  rw [uniformOfFintype_toMeasure_pi]
  let ν : Measure (Bool × Bool) := (PMF.uniformOfFintype (Bool × Bool)).toMeasure
  let F : Fin N → Bool × Bool → ℝ := fun j p => if j = u then f p else if j = v then g p else 1
  have hprod : ∀ m : Fin N → Bool × Bool,
      (∏ j : Fin N, F j (m j)) = f (m u) * g (m v) := fun m => by
    rw [← Finset.mul_prod_erase Finset.univ (fun j => F j (m j)) (Finset.mem_univ u)]
    have hv_mem : v ∈ Finset.univ.erase u := Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩
    rw [← Finset.mul_prod_erase (Finset.univ.erase u) (fun j => F j (m j)) hv_mem]
    have hrest : (∏ j ∈ (Finset.univ.erase u).erase v, F j (m j)) = 1 := by
      refine Finset.prod_eq_one fun j hj => ?_
      have hjv : j ≠ v := Finset.ne_of_mem_erase hj
      have hju : j ≠ u := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hj)
      simp [F, hju, hjv]
    rw [hrest, mul_one]
    simp [F, huv.symm]
  simp_rw [← hprod]
  rw [integral_fintype_prod_eq_prod (μ := fun _ : Fin N => ν) F]
  rw [← Finset.mul_prod_erase Finset.univ (fun j => ∫ p, F j p ∂ν) (Finset.mem_univ u)]
  have hv_mem : v ∈ Finset.univ.erase u := Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩
  rw [← Finset.mul_prod_erase (Finset.univ.erase u) (fun j => ∫ p, F j p ∂ν) hv_mem]
  have hrest : (∏ j ∈ (Finset.univ.erase u).erase v, ∫ p, F j p ∂ν) = 1 := by
    refine Finset.prod_eq_one fun j hj => ?_
    have hjv : j ≠ v := Finset.ne_of_mem_erase hj
    have hju : j ≠ u := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hj)
    simp [F, hju, hjv, ν, probReal_univ]
  rw [hrest, mul_one]
  simp [F, huv.symm, ν]

private noncomputable def alleleAvg (a : Bool × Bool) : ℝ :=
  (boolToSign a.1 + boolToSign a.2) / 2

private theorem alleleAvg_sq (a : Bool × Bool) :
    alleleAvg a * alleleAvg a = (1 + boolToSign a.1 * boolToSign a.2) / 2 := by
  unfold alleleAvg boolToSign
  cases a.1 <;> cases a.2 <;> norm_num

private theorem alleleDiff_sq_eq_sub_prod (a : Bool × Bool) :
    (boolToSign a.1 - boolToSign a.2) ^ 2 = (1 - boolToSign a.1 * boolToSign a.2) * 2 := by
  unfold boolToSign
  cases a.1 <;> cases a.2 <;> norm_num

private theorem singleLocus_kinship_and_inbreeding {T N : ℕ}
    (par : Fin T → Fin N → Fin N × Fin N) (g : ℕ) :
    (∀ u v : Fin N,
      (∫ s, alleleAvg (pedigreeAllele par g s u) * alleleAvg (pedigreeAllele par g s v)
        ∂(singleLocusPedigreeLaw T N)) = pedigreeKinship par g u v) ∧
    (∀ u : Fin N,
      (∫ s, boolToSign (pedigreeAllele par g s u).1 * boolToSign (pedigreeAllele par g s u).2
        ∂(singleLocusPedigreeLaw T N)) = pedigreeInbreeding par g u) := by
  induction g with
  | zero =>
    have hinb : ∀ u : Fin N,
        (∫ s, boolToSign (pedigreeAllele par 0 s u).1 * boolToSign (pedigreeAllele par 0 s u).2
          ∂(singleLocusPedigreeLaw T N)) = pedigreeInbreeding par 0 u := fun u => by
      change (∫ s, boolToSign (s.1 u).1 * boolToSign (s.1 u).2
        ∂(singleLocusPedigreeLaw T N)) = 0
      rw [integral_singleLocus_fst (fun m => boolToSign (m u).1 * boolToSign (m u).2),
        integral_genMeiosis_eval u (fun p => boolToSign p.1 * boolToSign p.2),
        integral_uniform_bool_prod]
      norm_num [boolToSign]
    refine ⟨fun u v => ?_, hinb⟩
    by_cases huv : u = v
    · subst huv
      simp_rw [alleleAvg_sq]
      rw [integral_div, integral_add (integrable_const _) (integrable_of_finite _),
        integral_const, probReal_univ, one_smul, hinb u]
      unfold pedigreeKinship pedigreeInbreeding
      simp
    · change (∫ s, alleleAvg (s.1 u) * alleleAvg (s.1 v)
        ∂(singleLocusPedigreeLaw T N)) = pedigreeKinship par 0 u v
      rw [integral_singleLocus_fst (fun m => alleleAvg (m u) * alleleAvg (m v)),
        integral_genMeiosis_mul_ne huv alleleAvg alleleAvg,
        integral_uniform_bool_prod]
      unfold pedigreeKinship alleleAvg boolToSign
      simp [huv]
  | succ g ih =>
    by_cases hg : g < T
    · let t₀ : Fin T := ⟨g, hg⟩
      have hinb : ∀ u : Fin N,
          (∫ s, boolToSign (pedigreeAllele par (g + 1) s u).1 *
              boolToSign (pedigreeAllele par (g + 1) s u).2
            ∂(singleLocusPedigreeLaw T N)) = pedigreeInbreeding par (g + 1) u := fun u => by
        let p := par t₀ u
        let F : SingleLocusPedigreeSpace T N → (Fin N → Bool × Bool) → ℝ := fun s m =>
          boolToSign (if (m u).1 then (pedigreeAllele par g s p.1).1
            else (pedigreeAllele par g s p.1).2) *
          boolToSign (if (m u).2 then (pedigreeAllele par g s p.2).1
            else (pedigreeAllele par g s p.2).2)
        have hF_eq : ∀ s : SingleLocusPedigreeSpace T N,
            boolToSign (pedigreeAllele par (g + 1) s u).1 *
              boolToSign (pedigreeAllele par (g + 1) s u).2 = F s (s.2 t₀) := fun s => by
          conv_lhs => simp only [pedigreeAllele, hg, dite_true]
        have hF_indep : ∀ s m m', F (s.1, Function.update s.2 t₀ m) m' = F s m' := fun s m m' => by
          dsimp only [F]
          rw [pedigreeAllele_update_ge par t₀ m s g le_rfl]
        simp_rw [hF_eq]
        rw [integral_singleLocus_cond_gen t₀ F hF_indep]
        have hinner : ∀ s : SingleLocusPedigreeSpace T N,
            (∫ m, F s m ∂(PMF.uniformOfFintype (Fin N → Bool × Bool)).toMeasure) =
              alleleAvg (pedigreeAllele par g s p.1) *
                alleleAvg (pedigreeAllele par g s p.2) := fun s => by
          dsimp only [F]
          rw [integral_genMeiosis_eval u (fun b =>
            boolToSign (if b.1 then (pedigreeAllele par g s p.1).1
              else (pedigreeAllele par g s p.1).2) *
            boolToSign (if b.2 then (pedigreeAllele par g s p.2).1
              else (pedigreeAllele par g s p.2).2)),
            integral_uniform_bool_prod]
          simp only [ite_true, ite_false, Bool.false_eq_true, alleleAvg]
          ring
        simp_rw [hinner]
        rw [ih.1 p.1 p.2]
        conv_rhs => simp only [pedigreeInbreeding, hg, dite_true]
      refine ⟨fun u v => ?_, hinb⟩
      by_cases huv : u = v
      · subst huv
        simp_rw [alleleAvg_sq]
        rw [integral_div, integral_add (integrable_const _) (integrable_of_finite _),
          integral_const, probReal_univ, one_smul, hinb u, ← pedigreeKinship_self]
      · let p := par t₀ u
        let q := par t₀ v
        let f : SingleLocusPedigreeSpace T N → Bool × Bool → ℝ := fun s b =>
          (boolToSign (if b.1 then (pedigreeAllele par g s p.1).1
              else (pedigreeAllele par g s p.1).2) +
            boolToSign (if b.2 then (pedigreeAllele par g s p.2).1
              else (pedigreeAllele par g s p.2).2)) / 2
        let f' : SingleLocusPedigreeSpace T N → Bool × Bool → ℝ := fun s b =>
          (boolToSign (if b.1 then (pedigreeAllele par g s q.1).1
              else (pedigreeAllele par g s q.1).2) +
            boolToSign (if b.2 then (pedigreeAllele par g s q.2).1
              else (pedigreeAllele par g s q.2).2)) / 2
        let F : SingleLocusPedigreeSpace T N → (Fin N → Bool × Bool) → ℝ :=
          fun s m => f s (m u) * f' s (m v)
        have hF_eq : ∀ s : SingleLocusPedigreeSpace T N,
            alleleAvg (pedigreeAllele par (g + 1) s u) *
              alleleAvg (pedigreeAllele par (g + 1) s v) = F s (s.2 t₀) := fun s => by
          conv_lhs => simp only [pedigreeAllele, hg, dite_true, alleleAvg]
        have hF_indep : ∀ s m m', F (s.1, Function.update s.2 t₀ m) m' = F s m' := fun s m m' => by
          dsimp only [F, f, f']
          rw [pedigreeAllele_update_ge par t₀ m s g le_rfl]
        simp_rw [hF_eq]
        rw [integral_singleLocus_cond_gen t₀ F hF_indep]
        have hinner : ∀ s : SingleLocusPedigreeSpace T N,
            (∫ m, F s m ∂(PMF.uniformOfFintype (Fin N → Bool × Bool)).toMeasure) =
              (alleleAvg (pedigreeAllele par g s p.1) * alleleAvg (pedigreeAllele par g s q.1) +
               alleleAvg (pedigreeAllele par g s p.1) * alleleAvg (pedigreeAllele par g s q.2) +
               alleleAvg (pedigreeAllele par g s p.2) * alleleAvg (pedigreeAllele par g s q.1) +
               alleleAvg (pedigreeAllele par g s p.2) * alleleAvg (pedigreeAllele par g s q.2)) /
                4 := fun s => by
          dsimp only [F]
          rw [integral_genMeiosis_mul_ne huv (f s) (f' s),
            integral_uniform_bool_prod, integral_uniform_bool_prod]
          dsimp only [f, f', alleleAvg]
          simp only [ite_true, ite_false, Bool.false_eq_true]
          ring
        simp_rw [hinner]
        rw [integral_div,
          integral_add (integrable_of_finite _) (integrable_of_finite _),
          integral_add (integrable_of_finite _) (integrable_of_finite _),
          integral_add (integrable_of_finite _) (integrable_of_finite _),
          ih.1 p.1 q.1, ih.1 p.1 q.2, ih.1 p.2 q.1, ih.1 p.2 q.2]
        conv_rhs => simp only [pedigreeKinship, hg, dite_true, huv, ite_false]
    · have hEq : ∀ s : SingleLocusPedigreeSpace T N,
          pedigreeAllele par (g + 1) s = pedigreeAllele par g s := fun s => by
        simp only [pedigreeAllele, hg, dite_false]
      have hK : ∀ u v : Fin N, pedigreeKinship par (g + 1) u v = pedigreeKinship par g u v :=
        fun u v => by simp only [pedigreeKinship, hg, dite_false]
      have hF : ∀ u : Fin N, pedigreeInbreeding par (g + 1) u = pedigreeInbreeding par g u :=
        fun u => by simp only [pedigreeInbreeding, hg, dite_false]
      refine ⟨fun u v => ?_, fun u => ?_⟩
      · simp_rw [hEq, hK]; exact ih.1 u v
      · simp_rw [hEq, hF]; exact ih.2 u

/-- Source: barton_etheridge_veber2017, secs. 2, 4. -/
theorem pedigreeMendelian_inbreeding_segVar {T N M : ℕ}
    (par : Fin T → Fin N → Fin N × Fin N) (g : ℕ) (u : Fin N) (k : Fin M) :
    (∫ ω, alleleDiff (pedigreeGenotype par g ω u) k ^ 2 ∂(pedigreeMendelianLaw T N M)) =
      (1 - pedigreeInbreeding par g u) * 2 := by
  change (∫ ω, (boolToSign (pedigreeAllele par g (ω k) u).1 -
      boolToSign (pedigreeAllele par g (ω k) u).2) ^ 2 ∂(pedigreeMendelianLaw T N M)) =
    (1 - pedigreeInbreeding par g u) * 2
  rw [pedigreeMendelian_eval_coord_integral k
    (fun s => (boolToSign (pedigreeAllele par g s u).1 -
      boolToSign (pedigreeAllele par g s u).2) ^ 2)]
  simp_rw [alleleDiff_sq_eq_sub_prod]
  rw [integral_mul_const, integral_sub (integrable_const _) (integrable_of_finite _),
    integral_const, probReal_univ, one_smul,
    (singleLocus_kinship_and_inbreeding par g).2 u]

/-- Source: barton_etheridge_veber2017, secs. 2, 4. -/
theorem pedigreeMendelian_alleleDiff_sq_eq_inbreeding {T N M : ℕ}
    (par : Fin T → Fin N → Fin N × Fin N) {g : ℕ} (hg : g ≤ T) (u : Fin N) (k : Fin M) :
    (∫ ω, alleleDiff (pedigreeGenotype par g ω u) k ^ 2 ∂(pedigreeMendelianLaw T N M)) =
      (1 - ((layeredPedigree par).inbreeding (layeredIdx g hg u) : ℝ)) * 2 := by
  rw [pedigreeMendelian_inbreeding_segVar,
    pedigreeInbreeding_eq_layeredPedigree_inbreeding par hg u]

/-- Source: barton_etheridge_veber2017, secs. 2, 4. -/
theorem pedigreeSegVar_eq_inbreeding {T N M : ℕ} (α : Fin M → ℝ)
    (par : Fin T → Fin N → Fin N × Fin N) (g : Fin T) (u₁ u₂ : Fin N) :
    pedigreeSegVar α par g u₁ u₂ =
      (1 - (pedigreeInbreeding par g.val u₁ + pedigreeInbreeding par g.val u₂) / 2) *
        ∑ k : Fin M, α k ^ 2 := by
  unfold pedigreeSegVar
  have hk : ∀ k : Fin M,
      (∫ ω, (alleleDiff (pedigreeGenotype par g.val ω u₁) k ^ 2 +
          alleleDiff (pedigreeGenotype par g.val ω u₂) k ^ 2) ∂(pedigreeMendelianLaw T N M)) =
        (1 - pedigreeInbreeding par g.val u₁) * 2 +
          (1 - pedigreeInbreeding par g.val u₂) * 2 := fun k => by
    rw [integral_add (integrable_of_finite _) (integrable_of_finite _),
      pedigreeMendelian_inbreeding_segVar, pedigreeMendelian_inbreeding_segVar]
  simp_rw [hk, ← Finset.sum_mul]
  ring

/-- Source: barton_etheridge_veber2017, secs. 2, 4. -/
theorem pedigreeMendelian_condSegVar_mean {T N M : ℕ} (α : Fin M → ℝ)
    (par : Fin T → Fin N → Fin N × Fin N) (g : ℕ) (u₁ u₂ : Fin N) :
    (∫ ω, condSegVar α (pedigreeGenotype par g ω u₁) (pedigreeGenotype par g ω u₂)
        ∂(pedigreeMendelianLaw T N M)) =
      (1 - (pedigreeInbreeding par g u₁ + pedigreeInbreeding par g u₂) / 2) *
        ∑ k : Fin M, α k ^ 2 := by
  unfold condSegVar
  rw [integral_const_mul, integral_finsetSum _ fun _ _ => integrable_of_finite _]
  have hk : ∀ k : Fin M,
      (∫ ω, α k ^ 2 * (alleleDiff (pedigreeGenotype par g ω u₁) k ^ 2 +
          alleleDiff (pedigreeGenotype par g ω u₂) k ^ 2) ∂(pedigreeMendelianLaw T N M)) =
        α k ^ 2 * ((1 - pedigreeInbreeding par g u₁) * 2 +
          (1 - pedigreeInbreeding par g u₂) * 2) := fun k => by
    rw [integral_const_mul, integral_add (integrable_of_finite _) (integrable_of_finite _),
      pedigreeMendelian_inbreeding_segVar, pedigreeMendelian_inbreeding_segVar]
  simp_rw [hk, ← Finset.sum_mul]
  ring

/-- Source: barton_etheridge_veber2017, secs. 2, 4. -/
theorem pedigreeMendelian_condSegVar_mean_self {T N M : ℕ} (α : Fin M → ℝ)
    (par : Fin T → Fin N → Fin N × Fin N) (g : ℕ) (u : Fin N) :
    (∫ ω, condSegVar α (pedigreeGenotype par g ω u) (pedigreeGenotype par g ω u)
        ∂(pedigreeMendelianLaw T N M)) =
      (1 - pedigreeInbreeding par g u) * ∑ k : Fin M, α k ^ 2 := by
  rw [pedigreeMendelian_condSegVar_mean]
  ring

/-- Source: barton_etheridge_veber2017, secs. 2, 4. -/
theorem pedigreeSegVar_eq_model_pedigreeSegVar {T N M : ℕ} (α : Fin M → ℝ)
    (par : Fin T → Fin N → Fin N × Fin N) (g : Fin T) (u : Fin N) :
    pedigreeSegVar α par g (par g u).1 (par g u).2 =
      InfinitesimalModel.pedigreeSegVar (layeredPedigree par)
        (2 * ∑ k : Fin M, α k ^ 2) (layeredIdx (g.val + 1) g.isLt u) := by
  have hg_le : g.val ≤ T := Nat.le_of_lt g.isLt
  have hmean :
      (∫ ω, condSegVar α (pedigreeGenotype par g.val ω (par g u).1)
          (pedigreeGenotype par g.val ω (par g u).2) ∂(pedigreeMendelianLaw T N M)) =
        pedigreeSegVar α par g (par g u).1 (par g u).2 := by
    rw [pedigreeMendelian_condSegVar_mean, pedigreeSegVar_eq_inbreeding]
  rw [← hmean]
  exact pedigree_inbreeding_segregation_variance (layeredPedigree par)
    (layeredPedigree_parents_succ par g.isLt u) α (fun _ => (1 : ℝ))
    (2 * ∑ k : Fin M, α k ^ 2) (by simp)
    (fun ω => pedigreeGenotype par g.val ω (par g u).1)
    (fun ω => pedigreeGenotype par g.val ω (par g u).2)
    (fun _ => integrable_of_finite _) (fun _ => integrable_of_finite _)
    (fun k => by
      simpa [mul_one] using pedigreeMendelian_alleleDiff_sq_eq_inbreeding par hg_le (par g u).1 k)
    (fun k => by
      simpa [mul_one] using pedigreeMendelian_alleleDiff_sq_eq_inbreeding par hg_le (par g u).2 k)

/-- Source: barton_etheridge_veber2017, Thm 1, sec. 4. -/
theorem bev_multigen_mendelian_selection_inbreeding_charFun {T N N' M : ℕ} (hM : 1 ≤ M)
    (α : Fin M → ℝ) (par : Fin T → Fin N → Fin N × Fin N)
    (p₁ p₂ : Fin T → Fin N' → Fin N)
    (W : Fin T → (Fin N → ℝ) → ℝ)
    {C : ℝ} (hC : 0 ≤ C) (hα : ∀ k, |α k| ≤ C / Real.sqrt M)
    (hW_nn : ∀ ω, 0 ≤ cumSelectionWeight W
      (fun g ω i => traitValue α (pedigreeGenotype par g.val ω i)) ω)
    (hW_pos : 0 < ∫ ω, cumSelectionWeight W
      (fun g ω i => traitValue α (pedigreeGenotype par g.val ω i)) ω
      ∂(pedigreeMendelianLaw T N M))
    (t : Fin T → Fin N' → ℝ) :
    (∑ g : Fin T,
      ∫ ω, ‖jointSegCharFun α
            (fun u => pedigreeGenotype par g.val ω (p₁ g u))
            (fun u => pedigreeGenotype par g.val ω (p₂ g u)) (t g) -
          multiGaussCharFun (fun u =>
            (1 - (pedigreeInbreeding par g.val (p₁ g u) +
              pedigreeInbreeding par g.val (p₂ g u)) / 2) * ∑ k : Fin M, α k ^ 2) (t g)‖
        ∂(multiGenTilt (pedigreeMendelianLaw T N M) W
          (fun g ω i => traitValue α (pedigreeGenotype par g.val ω i)))) ≤
      ∑ g : Fin T,
        ((∑ u : Fin N', t g u ^ 4) * C ^ 4 * (2 : ℝ) ^ 4 / (64 * Real.sqrt M) +
          (1 / 2 : ℝ) * (∑ u : Fin N', t g u ^ 2) *
            (Real.sqrt (∫ ω, cumSelectionWeight W
                (fun g ω i => traitValue α (pedigreeGenotype par g.val ω i)) ω ^ 2
                ∂(pedigreeMendelianLaw T N M)) /
              (∫ ω, cumSelectionWeight W
                (fun g ω i => traitValue α (pedigreeGenotype par g.val ω i)) ω
                ∂(pedigreeMendelianLaw T N M))) *
            (C ^ 2 * (2 : ℝ) ^ 2 / (2 * Real.sqrt M))) := by
  have h := bev_multigen_mendelian_selection_charFun hM α par p₁ p₂ W hC hα hW_nn hW_pos t
  have hvar : ∀ g : Fin T,
      (fun u => pedigreeSegVar α par g (p₁ g u) (p₂ g u)) =
        fun u =>
          (1 - (pedigreeInbreeding par g.val (p₁ g u) +
            pedigreeInbreeding par g.val (p₂ g u)) / 2) * ∑ k : Fin M, α k ^ 2 := fun g =>
    funext fun u => pedigreeSegVar_eq_inbreeding α par g (p₁ g u) (p₂ g u)
  simpa only [hvar] using h

end MultiGenMendelianTransmission

end Rhone.Statistics.InfinitesimalSelectionBEV
