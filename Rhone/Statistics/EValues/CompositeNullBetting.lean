/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.Independence.Integration
public import Mathlib.Probability.Martingale.Basic
public import Mathlib.Probability.ProductMeasure
public import Rhone.Statistics.FourLineageCoalescentChains
public import Rhone.Statistics.SelectionInference.TwoTimeTests
public import Rhone.Statistics.ObservationChannel.MeasureChannel
public import Rhone.Statistics.SelectionInference.TwoTimeWrightFisher
public import Rhone.Statistics.DependentPairedTest.FiniteProduct
public import Rhone.Statistics.EValues.Basic
public import Rhone.Statistics.PairObservationChannel.Agreement

/-! # Concrete composite-null betting e-processes for two-time, tree-balance, and noisy strata -/

@[expose] public section

open Filter Finset MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal MeasureTheory Topology

namespace Rhone.Statistics.EValues

open Rhone.Statistics.DependenceBudget
open Rhone.Statistics.DependentPairedTest
open Rhone.Statistics.ObservationChannel
open Rhone.Statistics.PairObservationChannel

section BettingEngine

theorem log_one_add_ge_quad {u : ℝ} (hu : |u| ≤ 1 / 2) :
    u - u ^ 2 ≤ Real.log (1 + u) := by
  have hu_lo : -(1 / 2 : ℝ) ≤ u := (abs_le.mp hu).1
  have hu_hi : u ≤ 1 / 2 := (abs_le.mp hu).2
  let f : ℝ → ℝ := fun t => Real.log (1 + t) - (t - t ^ 2)
  let f' : ℝ → ℝ := fun t => t * (1 + 2 * t) / (1 + t)
  have hf_deriv : ∀ t : ℝ, -(1 / 2 : ℝ) ≤ t → HasDerivAt f (f' t) t := by
    intro t ht
    have h1t : (1 + t : ℝ) ≠ 0 := by linarith
    have hd1 : HasDerivAt (fun s : ℝ => 1 + s) 1 t := (hasDerivAt_id t).const_add 1
    have hdlog : HasDerivAt (fun s : ℝ => Real.log (1 + s)) (1 / (1 + t)) t :=
      hd1.log h1t
    have hdpoly : HasDerivAt (fun s : ℝ => s - s ^ 2) (1 - 2 * t) t := by
      simpa [pow_one] using (hasDerivAt_id' t).fun_sub (hasDerivAt_pow 2 t)
    have hsub := hdlog.sub hdpoly
    have hEq : 1 / (1 + t) - (1 - 2 * t) = f' t := by
      dsimp only [f']
      field_simp [h1t]
      ring
    rwa [hEq] at hsub
  have hf0 : f 0 = 0 := by simp [f]
  rcases lt_trichotomy u 0 with hu_neg | rfl | hu_pos
  · have hcont : ContinuousOn f (Set.Icc u 0) := fun t ht =>
      (hf_deriv t (hu_lo.trans ht.1)).continuousAt.continuousWithinAt
    have hdiff : ∀ t ∈ Set.Ioo u 0, HasDerivAt f (f' t) t := fun t ht =>
      hf_deriv t (hu_lo.trans ht.1.le)
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f f' hu_neg hcont hdiff
    have hc_le : f' c ≤ 0 := by
      dsimp only [f']
      have h1 : 0 < 1 + c := by linarith [hc.1]
      have h2 : 0 ≤ 1 + 2 * c := by linarith [hc.1]
      have hnum : c * (1 + 2 * c) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hc.2.le h2
      exact div_nonpos_of_nonpos_of_nonneg hnum h1.le
    have hdiv_le : (f 0 - f u) / (0 - u) ≤ 0 := by rwa [← hslope]
    have hden : 0 < 0 - u := by linarith
    have hfu : 0 ≤ f u := by
      have hnum : f 0 - f u ≤ 0 := (div_nonpos_iff.mp hdiv_le).elim
        (fun h => by linarith [h.2]) (fun h => h.1)
      linarith [hf0]
    dsimp only [f] at hfu
    linarith
  · simp
  · have hcont : ContinuousOn f (Set.Icc 0 u) := fun t ht =>
      (hf_deriv t (by linarith [ht.1])).continuousAt.continuousWithinAt
    have hdiff : ∀ t ∈ Set.Ioo 0 u, HasDerivAt f (f' t) t := fun t ht =>
      hf_deriv t (by linarith [ht.1])
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f f' hu_pos hcont hdiff
    have hc_ge : 0 ≤ f' c := by
      dsimp only [f']
      have h1 : 0 < 1 + c := by linarith [hc.1]
      have h2 : 0 ≤ 1 + 2 * c := by linarith [hc.1]
      exact div_nonneg (mul_nonneg hc.1.le h2) h1.le
    have hdiv_ge : 0 ≤ (f u - f 0) / (u - 0) := by rwa [← hslope]
    have hden : 0 < u - 0 := by linarith
    have hfu : 0 ≤ f u := by
      have hnum : 0 ≤ f u - f 0 := (div_nonneg_iff.mp hdiv_ge).elim
        (fun h => h.1) (fun h => by linarith [h.2])
      linarith [hf0]
    dsimp only [f] at hfu
    linarith

def bettingProcess {X : Type*} (Z : X → ℝ) (lam : ℝ) (t : ℕ) (ω : ℕ → X) : ℝ :=
  ∏ k ∈ Finset.range t, (1 + lam * Z (ω k))

def bettingFiniteVal {X : Type*} (Z : X → ℝ) (lam : ℝ) (L : ℕ) (ω : Fin L → X) : ℝ :=
  ∏ t : Fin L, (1 + lam * Z (ω t))

def coordFiltration (X : Type*) [MeasurableSpace X] :
    Filtration ℕ (inferInstance : MeasurableSpace (ℕ → X)) where
  seq t := MeasurableSpace.comap (fun (ω : ℕ → X) (k : Fin t) => ω k.val) inferInstance
  mono' := by
    intro s t hst
    dsimp only
    let proj : (Fin t → X) → (Fin s → X) := fun v k => v ⟨k.val, lt_of_lt_of_le k.isLt hst⟩
    have hproj : Measurable proj := measurable_pi_iff.mpr fun k => measurable_pi_apply _
    have hcomp : (fun (ω : ℕ → X) (k : Fin s) => ω k.val) =
        proj ∘ (fun (ω : ℕ → X) (k : Fin t) => ω k.val) := rfl
    rw [hcomp, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono hproj.comap_le
  le' t := by
    have hm : Measurable (fun (ω : ℕ → X) (k : Fin t) => ω k.val) :=
      measurable_pi_iff.mpr fun k => measurable_pi_apply k.val
    exact hm.comap_le

theorem integral_lawToMeasure {X : Type*} [Fintype X] [MeasurableSpace X]
    [DiscreteMeasurableSpace X] (Q : Law X) (f : X → ℝ) :
    ∫ x, f x ∂(lawToMeasure Q) = rejection Q f := by
  unfold lawToMeasure rejection
  rw [integral_finsetSum_measure]
  · refine Finset.sum_congr rfl fun x _ => ?_
    rw [integral_smul_measure, integral_dirac, smul_eq_mul, ENNReal.toReal_ofReal (Q.nonneg x)]
  · intro x _
    exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top

noncomputable def iidStreamMeasure {X : Type*} [Fintype X] [MeasurableSpace X] (Q : Law X) :
    Measure (ℕ → X) :=
  Measure.infinitePi (fun _ : ℕ => lawToMeasure Q)

instance iidStreamMeasure_isProbabilityMeasure {X : Type*} [Fintype X] [MeasurableSpace X]
    (Q : Law X) : IsProbabilityMeasure (iidStreamMeasure Q) := by
  unfold iidStreamMeasure
  infer_instance

lemma rejection_const_add_mul {X : Type*} [Fintype X] (Q : Law X) (Z : X → ℝ) (a b : ℝ) :
    rejection Q (fun x => a + b * Z x) = a + b * rejection Q Z := by
  unfold rejection
  calc
    ∑ x, Q.mass x * (a + b * Z x)
      = (∑ x, Q.mass x * a) + ∑ x, b * (Q.mass x * Z x) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun x _ => ?_
          ring
    _ = (∑ x, Q.mass x) * a + b * ∑ x, Q.mass x * Z x := by
          rw [← Finset.sum_mul, ← Finset.mul_sum]
    _ = a + b * ∑ x, Q.mass x * Z x := by rw [Q.total, one_mul]

lemma abs_rejection_le_one {X : Type*} [Fintype X] (Q : Law X) {Z : X → ℝ}
    (hZ : ∀ x, |Z x| ≤ 1) :
    |rejection Q Z| ≤ 1 := by
  unfold rejection
  calc
    |∑ x, Q.mass x * Z x|
      ≤ ∑ x, |Q.mass x * Z x| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ x, Q.mass x * |Z x| := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [abs_mul, abs_of_nonneg (Q.nonneg x)]
    _ ≤ ∑ x, Q.mass x * 1 := by
          refine Finset.sum_le_sum fun x _ =>
            mul_le_mul_of_nonneg_left (hZ x) (Q.nonneg x)
    _ = 1 := by simp [Q.total]

theorem bettingProcess_stronglyAdapted {X : Type*} [MeasurableSpace X] [DiscreteMeasurableSpace X]
    (Z : X → ℝ) (lam : ℝ) :
    StronglyAdapted (coordFiltration X) (bettingProcess Z lam) := by
  intro t
  let g : (Fin t → X) → ℝ := fun v => ∏ k : Fin t, (1 + lam * Z (v k))
  have hg : Measurable g := by
    refine Finset.measurable_prod Finset.univ fun k _ => ?_
    exact measurable_const.add (measurable_const.mul ((Measurable.of_discrete (f := Z)).comp
      (measurable_pi_apply k)))
  have hcoord : Measurable[coordFiltration X t] (fun (ω : ℕ → X) (k : Fin t) => ω k.val) :=
    fun _ hs => ⟨_, hs, rfl⟩
  have hcomp : bettingProcess Z lam t = g ∘ (fun (ω : ℕ → X) (k : Fin t) => ω k.val) := by
    funext ω
    unfold bettingProcess
    dsimp only [Function.comp_apply, g]
    exact (Fin.prod_univ_eq_prod_range (fun k => 1 + lam * Z (ω k)) t).symm
  rw [hcomp]
  exact (hg.comp hcoord).stronglyMeasurable

theorem bettingProcess_integrable {X : Type*} [Fintype X] [MeasurableSpace X]
    [DiscreteMeasurableSpace X] (Q : Law X) (Z : X → ℝ) (lam : ℝ) (t : ℕ) :
    Integrable (bettingProcess Z lam t) (iidStreamMeasure Q) := by
  have hm : AEStronglyMeasurable (bettingProcess Z lam t) (iidStreamMeasure Q) :=
    ((bettingProcess_stronglyAdapted Z lam t).mono ((coordFiltration X).le t)).aestronglyMeasurable
  let C : ℝ := ∑ x : X, |1 + lam * Z x|
  refine Integrable.of_bound hm (C ^ t) (Eventually.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs]
  unfold bettingProcess
  rw [Finset.abs_prod]
  calc
    ∏ k ∈ Finset.range t, |1 + lam * Z (ω k)|
      ≤ ∏ _k ∈ Finset.range t, C := by
          refine Finset.prod_le_prod₀ (fun k _ => abs_nonneg _) fun k _ => ?_
          exact Finset.single_le_sum (fun x _ => abs_nonneg (1 + lam * Z x)) (Finset.mem_univ (ω k))
    _ = C ^ t := by simp

theorem bettingProcess_supermartingale {X : Type*} [Fintype X] [MeasurableSpace X]
    [DiscreteMeasurableSpace X] (Q : Law X) (Z : X → ℝ) (lam : ℝ)
    (hnonneg : ∀ x, 0 ≤ 1 + lam * Z x) (hdrift : lam * rejection Q Z ≤ 0) :
    Supermartingale (bettingProcess Z lam) (coordFiltration X) (iidStreamMeasure Q) := by
  classical
  let μ : Measure (ℕ → X) := iidStreamMeasure Q
  refine supermartingale_of_setIntegral_succ_le
    (bettingProcess_stronglyAdapted Z lam) (bettingProcess_integrable Q Z lam) ?_
  intro t s hs
  rcases hs with ⟨s₀, hs₀, rfl⟩
  let s' : Set (ℕ → X) := (fun (ω : ℕ → X) (k : Fin t) => ω k.val) ⁻¹' s₀
  have hs_top : MeasurableSet s' := (coordFiltration X).le t s' ⟨s₀, hs₀, rfl⟩
  let Y₁ : (ℕ → X) → ℝ := s'.indicator (bettingProcess Z lam t)
  let Y₂ : (ℕ → X) → ℝ := fun ω => 1 + lam * Z (ω t)
  have hstep : s'.indicator (bettingProcess Z lam (t + 1)) = fun ω => Y₁ ω * Y₂ ω := by
    funext ω
    by_cases hω : ω ∈ s'
    · simp only [Y₁, Y₂, Set.indicator_of_mem hω, bettingProcess, Finset.prod_range_succ]
    · simp only [Y₁, Set.indicator_of_notMem hω, zero_mul]
  have hindep_all : iIndepFun (fun (k : ℕ) (ω : ℕ → X) => ω k) μ :=
    iIndepFun_infinitePi (P := fun _ : ℕ => lawToMeasure Q) (X := fun _ x => x)
      (fun _ => measurable_id)
  have hindep_fin :
      IndepFun (fun (ω : ℕ → X) (k : Finset.range t) => ω k.val)
        (fun (ω : ℕ → X) (k : ({t} : Finset ℕ)) => ω k.val) μ :=
    hindep_all.indepFun_finset (Finset.range t) {t} (by simp) (fun k => measurable_pi_apply k)
  let φ₁ : (Finset.range t → X) → ℝ := fun v =>
    if (fun k : Fin t => v ⟨k.val, Finset.mem_range.mpr k.isLt⟩) ∈ s₀ then
      ∏ k : Fin t, (1 + lam * Z (v ⟨k.val, Finset.mem_range.mpr k.isLt⟩))
    else 0
  let φ₂ : (({t} : Finset ℕ) → X) → ℝ := fun w =>
    1 + lam * Z (w ⟨t, Finset.mem_singleton_self t⟩)
  have hφ₁ : Measurable φ₁ := by
    have hproj : Measurable (fun (v : Finset.range t → X) (k : Fin t) =>
        v ⟨k.val, Finset.mem_range.mpr k.isLt⟩) :=
      measurable_pi_iff.mpr fun k => measurable_pi_apply _
    have hprod : Measurable (fun v : Finset.range t → X =>
        ∏ k : Fin t, (1 + lam * Z (v ⟨k.val, Finset.mem_range.mpr k.isLt⟩))) :=
      Finset.measurable_prod Finset.univ fun k _ =>
        measurable_const.add (measurable_const.mul
          ((Measurable.of_discrete (f := Z)).comp (measurable_pi_apply _)))
    exact Measurable.ite (hs₀.preimage hproj) hprod measurable_const
  have hφ₂ : Measurable φ₂ :=
    measurable_const.add (measurable_const.mul
      ((Measurable.of_discrete (f := Z)).comp (measurable_pi_apply _)))
  have hY₁_eq : Y₁ = φ₁ ∘ (fun (ω : ℕ → X) (k : Finset.range t) => ω k.val) := by
    funext ω
    dsimp only [Y₁, φ₁, Function.comp_apply]
    by_cases hmem : ω ∈ s'
    · have hmem₀ : (fun k : Fin t => ω k.val) ∈ s₀ := hmem
      rw [Set.indicator_of_mem hmem, ite_eq_left hmem₀]
      unfold bettingProcess
      exact (Fin.prod_univ_eq_prod_range (fun k => 1 + lam * Z (ω k)) t).symm
    · have hmem₀ : (fun k : Fin t => ω k.val) ∉ s₀ := hmem
      rw [Set.indicator_of_notMem hmem, ite_eq_right hmem₀]
  have hY₂_eq : Y₂ = φ₂ ∘ (fun (ω : ℕ → X) (k : ({t} : Finset ℕ)) => ω k.val) := rfl
  have hY_indep : IndepFun Y₁ Y₂ μ := by
    rw [hY₁_eq, hY₂_eq]
    exact hindep_fin.comp hφ₁ hφ₂
  have hY₁_meas : AEStronglyMeasurable Y₁ μ :=
    (((bettingProcess_stronglyAdapted Z lam t).mono ((coordFiltration X).le t)).indicator
      hs_top).aestronglyMeasurable
  have hY₂_meas : AEStronglyMeasurable Y₂ μ :=
    (measurable_const.add (measurable_const.mul
      ((Measurable.of_discrete (f := Z)).comp (measurable_pi_apply t)))).aestronglyMeasurable
  have hY₂_int : ∫ ω, Y₂ ω ∂μ = 1 + lam * rejection Q Z := by
    have hmap : μ.map (fun ω : ℕ → X => ω t) = lawToMeasure Q :=
      Measure.infinitePi_map_eval (μ := fun _ : ℕ => lawToMeasure Q) t
    have heval_meas : Measurable (fun ω : ℕ → X => ω t) := measurable_pi_apply t
    have hf_meas : AEStronglyMeasurable (fun x : X => 1 + lam * Z x)
        (μ.map (fun ω : ℕ → X => ω t)) :=
      (measurable_const.add (measurable_const.mul
        (Measurable.of_discrete (f := Z)))).aestronglyMeasurable
    have hstep_map : ∫ ω, (fun x => 1 + lam * Z x) (ω t) ∂μ =
        ∫ x, (1 + lam * Z x) ∂(μ.map (fun ω : ℕ → X => ω t)) :=
      (integral_map heval_meas.aemeasurable hf_meas).symm
    change ∫ ω, (fun x => 1 + lam * Z x) (ω t) ∂μ = 1 + lam * rejection Q Z
    rw [hstep_map, hmap, integral_lawToMeasure, rejection_const_add_mul]
  have hY₁_nonneg : 0 ≤ ∫ ω, Y₁ ω ∂μ := by
    refine integral_nonneg fun ω => ?_
    change (0 : ℝ) ≤ Y₁ ω
    by_cases hω : ω ∈ s'
    · simp only [Y₁, Set.indicator_of_mem hω, bettingProcess]
      exact Finset.prod_nonneg fun k _ => hnonneg (ω k)
    · simp only [Y₁, Set.indicator_of_notMem hω, le_refl]
  change ∫ ω in s', bettingProcess Z lam (t + 1) ω ∂μ ≤ ∫ ω in s', bettingProcess Z lam t ω ∂μ
  rw [← integral_indicator hs_top, ← integral_indicator hs_top, hstep]
  change ∫ ω, Y₁ ω * Y₂ ω ∂μ ≤ ∫ ω, Y₁ ω ∂μ
  rw [hY_indep.integral_fun_mul_eq_mul_integral hY₁_meas hY₂_meas, hY₂_int]
  have hle1 : 1 + lam * rejection Q Z ≤ 1 := by linarith
  calc
    (∫ ω, Y₁ ω ∂μ) * (1 + lam * rejection Q Z) ≤ (∫ ω, Y₁ ω ∂μ) * 1 :=
      mul_le_mul_of_nonneg_left hle1 hY₁_nonneg
    _ = ∫ ω, Y₁ ω ∂μ := mul_one _

noncomputable def bettingProcess_testSupermartingale {X : Type*} [Fintype X] [MeasurableSpace X]
    [DiscreteMeasurableSpace X] (Q : Law X) (Z : X → ℝ) (lam : ℝ)
    (hnonneg : ∀ x, 0 ≤ 1 + lam * Z x) (hdrift : lam * rejection Q Z ≤ 0) :
    TestSupermartingale (coordFiltration X) (iidStreamMeasure Q) where
  process := bettingProcess Z lam
  supermartingale := bettingProcess_supermartingale Q Z lam hnonneg hdrift
  nonneg := fun _ ω => Finset.prod_nonneg fun k _ => hnonneg (ω k)
  init_le_one := by
    simp [bettingProcess]

theorem bettingProcess_finite_expect {X : Type*} [Fintype X] (Q : Law X) (Z : X → ℝ)
    (lam : ℝ) (L : ℕ) :
    rejection (iid Q L) (bettingFiniteVal Z lam L) = (1 + lam * rejection Q Z) ^ L := by
  unfold bettingFiniteVal
  rw [expectation_product Q L (fun _ x => 1 + lam * Z x)]
  simp only [rejection_const_add_mul, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

theorem bettingProcess_finite_expect_eq_one {X : Type*} [Fintype X] (Q : Law X) (Z : X → ℝ)
    (lam : ℝ) (L : ℕ) (hmean : rejection Q Z = 0) :
    rejection (iid Q L) (bettingFiniteVal Z lam L) = 1 := by
  rw [bettingProcess_finite_expect, hmean, mul_zero, add_zero, one_pow]

noncomputable def bettingProcess_finiteEValue {X : Type*} [Fintype X] (Q : Law X) (Z : X → ℝ)
    (lam : ℝ) (L : ℕ) (hnonneg : ∀ x, 0 ≤ 1 + lam * Z x)
    (hdrift : lam * rejection Q Z ≤ 0) :
    FiniteEValue (iid Q L) where
  val := bettingFiniteVal Z lam L
  nonneg := fun ω => Finset.prod_nonneg fun t _ => hnonneg (ω t)
  expect_le_one := by
    rw [bettingProcess_finite_expect]
    have h0 : 0 ≤ 1 + lam * rejection Q Z := by
      rw [← rejection_const_add_mul]
      exact Finset.sum_nonneg fun x _ => mul_nonneg (Q.nonneg x) (hnonneg x)
    exact pow_le_one₀ h0 (by linarith)

theorem bettingProcess_kelly_log_growth {X : Type*} [Fintype X] (Q : Law X) {Z : X → ℝ}
    (hZ : ∀ x, |Z x| ≤ 1) (hμ : rejection Q Z ≠ 0) :
    let μ := rejection Q Z
    let lam := μ / 2
    (∀ x, 1 / 2 ≤ 1 + lam * Z x ∧ 0 < 1 + lam * Z x) ∧
    0 < μ ^ 2 / 4 ∧
    μ ^ 2 / 4 ≤ rejection Q (fun x => Real.log (1 + lam * Z x)) ∧
    ∀ L : ℕ, (L : ℝ) * (μ ^ 2 / 4) ≤
      rejection (iid Q L) (fun ω => Real.log (bettingFiniteVal Z lam L ω)) := by
  intro μ lam
  have hμ_abs : |μ| ≤ 1 := abs_rejection_le_one Q hZ
  have hprod_abs : ∀ x, |lam * Z x| ≤ 1 / 2 := by
    intro x
    rw [abs_mul]
    have hlam : |lam| ≤ 1 / 2 := by
      dsimp only [lam]
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
    calc
      |lam| * |Z x| ≤ (1 / 2) * 1 :=
        mul_le_mul hlam (hZ x) (abs_nonneg _) (by norm_num)
      _ = 1 / 2 := mul_one _
  have hpos : ∀ x, 1 / 2 ≤ 1 + lam * Z x ∧ 0 < 1 + lam * Z x := by
    intro x
    have hlo : -(1 / 2 : ℝ) ≤ lam * Z x := (abs_le.mp (hprod_abs x)).1
    exact ⟨by linarith, by linarith⟩
  have hgrowth_pos : 0 < μ ^ 2 / 4 := by
    have hsq : 0 < μ ^ 2 := sq_pos_of_ne_zero hμ
    linarith
  have hstep : μ ^ 2 / 4 ≤ rejection Q (fun x => Real.log (1 + lam * Z x)) := by
    have hpt : ∀ x, lam * Z x - lam ^ 2 ≤ Real.log (1 + lam * Z x) := by
      intro x
      have hlog := log_one_add_ge_quad (hprod_abs x)
      have hZsq : (Z x) ^ 2 ≤ 1 := by
        have h1 := sq_le_sq₀ (abs_nonneg (Z x)) (by norm_num : (0 : ℝ) ≤ 1) |>.mpr (hZ x)
        simpa [sq_abs] using h1
      have hquad : (lam * Z x) ^ 2 ≤ lam ^ 2 := by
        rw [mul_pow]
        calc
          lam ^ 2 * (Z x) ^ 2 ≤ lam ^ 2 * 1 := mul_le_mul_of_nonneg_left hZsq (sq_nonneg lam)
          _ = lam ^ 2 := mul_one _
      linarith
    have hrej : rejection Q (fun x => -(lam ^ 2) + lam * Z x) ≤
        rejection Q (fun x => Real.log (1 + lam * Z x)) := by
      unfold rejection
      refine Finset.sum_le_sum fun x _ =>
        mul_le_mul_of_nonneg_left (by linarith [hpt x]) (Q.nonneg x)
    rw [rejection_const_add_mul] at hrej
    have halg : -(lam ^ 2) + lam * μ = μ ^ 2 / 4 := by
      dsimp only [lam]
      ring
    linarith
  refine ⟨hpos, hgrowth_pos, hstep, ?_⟩
  intro L
  have hlog_prod : ∀ ω : Fin L → X,
      Real.log (bettingFiniteVal Z lam L ω) = ∑ t : Fin L, Real.log (1 + lam * Z (ω t)) := by
    intro ω
    unfold bettingFiniteVal
    exact Real.log_prod fun t _ => (hpos (ω t)).2.ne'
  have hrej_sum :
      rejection (iid Q L) (fun ω => Real.log (bettingFiniteVal Z lam L ω)) =
      (L : ℝ) * rejection Q (fun x => Real.log (1 + lam * Z x)) := by
    simp_rw [hlog_prod]
    conv_lhs => unfold rejection
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    have hcoord : ∀ t : Fin L,
        ∑ ω : Fin L → X, (iid Q L).mass ω * Real.log (1 + lam * Z (ω t)) =
        rejection Q (fun x => Real.log (1 + lam * Z x)) :=
      fun t => expectation_coordinate Q L (fun x => Real.log (1 + lam * Z x)) t
    simp_rw [hcoord, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hrej_sum]
  exact mul_le_mul_of_nonneg_left hstep (Nat.cast_nonneg L)

end BettingEngine

section TwoTimeBetting

abbrev TwoTimeObs (n1 n2 : ℕ) := Fin (n1 + 1) × Fin (n2 + 1)

noncomputable def twoTimeScore (n1 n2 i : ℕ) : TwoTimeObs n1 n2 → ℝ :=
  fun (a, b) =>
    ((if a.1 = i then (i : ℝ) * (1 - (b.1 : ℝ) / (n2 : ℝ)) else 0) -
     (if a.1 = i - 1 then ((n1 + 1 - i : ℕ) : ℝ) * ((b.1 : ℝ) / (n2 : ℝ)) else 0)) / (n1 : ℝ)

theorem abs_twoTimeScore_le_one {n1 n2 i : ℕ} (hi1 : 1 ≤ i) (hin : i ≤ n1) (hn2 : 1 ≤ n2)
    (obs : TwoTimeObs n1 n2) :
    |twoTimeScore n1 n2 i obs| ≤ 1 := by
  rcases obs with ⟨a, b⟩
  have hn1pos : (0 : ℝ) < (n1 : ℝ) := by exact_mod_cast (by omega : 0 < n1)
  have hn2pos : (0 : ℝ) < (n2 : ℝ) := by exact_mod_cast (by omega : 0 < n2)
  have hb0 : 0 ≤ (b.1 : ℝ) / (n2 : ℝ) := div_nonneg (Nat.cast_nonneg _) hn2pos.le
  have hb1 : (b.1 : ℝ) / (n2 : ℝ) ≤ 1 := by
    rw [div_le_one hn2pos]
    exact_mod_cast Nat.le_of_lt_succ b.2
  unfold twoTimeScore
  by_cases ha1 : a.1 = i
  · have ha2 : i ≠ i - 1 := by omega
    simp only [ha1, ha2, ↓reduceIte, sub_zero]
    rw [abs_of_nonneg (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (by linarith)) hn1pos.le),
      div_le_one hn1pos]
    have hi_le : (i : ℝ) ≤ (n1 : ℝ) := by exact_mod_cast hin
    nlinarith
  · by_cases ha2 : a.1 = i - 1
    · have ha1' : i - 1 ≠ i := by omega
      simp only [ha2, ha1', ↓reduceIte, zero_sub, neg_div, abs_neg]
      rw [abs_of_nonneg (div_nonneg (mul_nonneg (Nat.cast_nonneg _) hb0) hn1pos.le),
        div_le_one hn1pos]
      have hsub_le : ((n1 + 1 - i : ℕ) : ℝ) ≤ (n1 : ℝ) := by
        exact_mod_cast (by omega : n1 + 1 - i ≤ n1)
      nlinarith
    · simp [ha1, ha2]

theorem twoTimeScore_minimal_values :
    twoTimeScore 2 1 2 (⟨2, by omega⟩, ⟨0, by omega⟩) = 1 ∧
    twoTimeScore 2 1 2 (⟨1, by omega⟩, ⟨1, by omega⟩) = -(1 / 2) := by
  unfold twoTimeScore
  norm_num

lemma binomProb_nonneg {n i : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    0 ≤ Rhone.Statistics.SelectionInference.TwoTimeTests.binomProb n i p := by
  unfold Rhone.Statistics.SelectionInference.TwoTimeTests.binomProb
  have h1p : 0 ≤ 1 - p := sub_nonneg.mpr hp1
  positivity

noncomputable def twoTimeLaw {ι : Type*} [Fintype ι] (n1 n2 : ℕ) (w x y : ι → ℝ)
    (hw0 : ∀ k, 0 ≤ w k) (hw1 : ∑ k, w k = 1)
    (hx : ∀ k, 0 ≤ x k ∧ x k ≤ 1) (hy : ∀ k, 0 ≤ y k ∧ y k ≤ 1) :
    Law (TwoTimeObs n1 n2) where
  mass obs := Rhone.Statistics.SelectionInference.TwoTimeTests.twoTimeSpectrum n1 n2 w x y obs.1.1 obs.2.1
  nonneg obs := by
    unfold Rhone.Statistics.SelectionInference.TwoTimeTests.twoTimeSpectrum
    refine Finset.sum_nonneg fun k _ => ?_
    exact mul_nonneg (mul_nonneg (hw0 k) (binomProb_nonneg (hx k).1 (hx k).2))
      (binomProb_nonneg (hy k).1 (hy k).2)
  total := by
    rw [Fintype.sum_prod_type]
    unfold Rhone.Statistics.SelectionInference.TwoTimeTests.twoTimeSpectrum
    calc
      ∑ a : Fin (n1 + 1), ∑ b : Fin (n2 + 1),
          ∑ k : ι, w k * Rhone.Statistics.SelectionInference.TwoTimeTests.binomProb n1 a.1 (x k) *
            Rhone.Statistics.SelectionInference.TwoTimeTests.binomProb n2 b.1 (y k)
        = ∑ a : Fin (n1 + 1), ∑ k : ι,
            w k * Rhone.Statistics.SelectionInference.TwoTimeTests.binomProb n1 a.1 (x k) *
              ∑ b : Fin (n2 + 1), Rhone.Statistics.SelectionInference.TwoTimeTests.binomProb n2 b.1 (y k) := by
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k _ => (Finset.mul_sum ..).symm
      _ = ∑ a : Fin (n1 + 1), ∑ k : ι, w k * Rhone.Statistics.SelectionInference.TwoTimeTests.binomProb n1 a.1 (x k) := by
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun k _ => ?_
            rw [Rhone.Statistics.SelectionInference.TwoTimeTests.sum_binomProb, mul_one]
      _ = ∑ k : ι, w k * ∑ a : Fin (n1 + 1), Rhone.Statistics.SelectionInference.TwoTimeTests.binomProb n1 a.1 (x k) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k _ => (Finset.mul_sum ..).symm
      _ = 1 := by
            simp_rw [Rhone.Statistics.SelectionInference.TwoTimeTests.sum_binomProb, mul_one]
            exact hw1

private lemma rejection_twoTimeScore_of_mass {n1 n2 i : ℕ} (hi1 : 1 ≤ i) (hin : i ≤ n1)
    (Q : Law (TwoTimeObs n1 n2)) (S : ℕ → ℕ → ℝ)
    (hQ : ∀ (a : Fin (n1 + 1)) (b : Fin (n2 + 1)), Q.mass (a, b) = S a.1 b.1) :
    rejection Q (twoTimeScore n1 n2 i) =
    Rhone.Statistics.SelectionInference.TwoTimeTests.twoTimeTest n1 n2 S i / (n1 : ℝ) := by
  unfold rejection twoTimeScore
  rw [Fintype.sum_prod_type]
  have hrew :
      ∑ a : Fin (n1 + 1), ∑ b : Fin (n2 + 1),
        Q.mass (a, b) *
          (((if a.1 = i then (i : ℝ) * (1 - (b.1 : ℝ) / (n2 : ℝ)) else 0) -
            (if a.1 = i - 1 then ((n1 + 1 - i : ℕ) : ℝ) * ((b.1 : ℝ) / (n2 : ℝ)) else 0)) /
            (n1 : ℝ)) =
      ∑ a : Fin (n1 + 1), ∑ b : Fin (n2 + 1),
        S a.1 b.1 *
          (((if a.1 = i then (i : ℝ) * (1 - (b.1 : ℝ) / (n2 : ℝ)) else 0) -
            (if a.1 = i - 1 then ((n1 + 1 - i : ℕ) : ℝ) * ((b.1 : ℝ) / (n2 : ℝ)) else 0)) /
            (n1 : ℝ)) := by
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [hQ a b]
  rw [hrew]
  have hsplit :
      ∑ a : Fin (n1 + 1), ∑ b : Fin (n2 + 1),
        S a.1 b.1 *
          (((if a.1 = i then (i : ℝ) * (1 - (b.1 : ℝ) / (n2 : ℝ)) else 0) -
            (if a.1 = i - 1 then ((n1 + 1 - i : ℕ) : ℝ) * ((b.1 : ℝ) / (n2 : ℝ)) else 0)) /
            (n1 : ℝ)) =
      ((∑ a : Fin (n1 + 1), ∑ b : Fin (n2 + 1),
          if a.1 = i then (i : ℝ) * ((1 - (b.1 : ℝ) / (n2 : ℝ)) * S a.1 b.1) else 0) -
       (∑ a : Fin (n1 + 1), ∑ b : Fin (n2 + 1),
          if a.1 = i - 1 then
            ((n1 + 1 - i : ℕ) : ℝ) * (((b.1 : ℝ) / (n2 : ℝ)) * S a.1 b.1)
          else 0)) / (n1 : ℝ) := by
    rw [sub_div, Finset.sum_div, Finset.sum_div, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_div, Finset.sum_div, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    split_ifs <;> ring
  rw [hsplit]
  have hsum1 :
      ∑ a : Fin (n1 + 1), ∑ b : Fin (n2 + 1),
        (if a.1 = i then (i : ℝ) * ((1 - (b.1 : ℝ) / (n2 : ℝ)) * S a.1 b.1) else 0) =
      (i : ℝ) * ∑ b : Fin (n2 + 1), (1 - (b.1 : ℝ) / (n2 : ℝ)) * S i b.1 := by
    rw [Finset.sum_eq_single (⟨i, by omega⟩ : Fin (n1 + 1))]
    · simp [Finset.mul_sum]
    · intro a _ hne
      have hne' : a.1 ≠ i := fun h => hne (Fin.ext h)
      simp [hne']
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  have hsum2 :
      ∑ a : Fin (n1 + 1), ∑ b : Fin (n2 + 1),
        (if a.1 = i - 1 then
          ((n1 + 1 - i : ℕ) : ℝ) * (((b.1 : ℝ) / (n2 : ℝ)) * S a.1 b.1)
        else 0) =
      ((n1 + 1 - i : ℕ) : ℝ) * ∑ b : Fin (n2 + 1), ((b.1 : ℝ) / (n2 : ℝ)) * S (i - 1) b.1 := by
    rw [Finset.sum_eq_single (⟨i - 1, by omega⟩ : Fin (n1 + 1))]
    · simp [Finset.mul_sum]
    · intro a _ hne
      have hne' : a.1 ≠ i - 1 := fun h => hne (Fin.ext h)
      simp [hne']
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  rw [hsum1, hsum2]
  rfl

theorem rejection_twoTimeScore {ι : Type*} [Fintype ι] {n1 n2 i : ℕ}
    (hi1 : 1 ≤ i) (hin : i ≤ n1) (w x y : ι → ℝ)
    (hw0 : ∀ k, 0 ≤ w k) (hw1 : ∑ k, w k = 1)
    (hx : ∀ k, 0 ≤ x k ∧ x k ≤ 1) (hy : ∀ k, 0 ≤ y k ∧ y k ≤ 1) :
    rejection (twoTimeLaw n1 n2 w x y hw0 hw1 hx hy) (twoTimeScore n1 n2 i) =
    Rhone.Statistics.SelectionInference.TwoTimeTests.twoTimeTest n1 n2 (Rhone.Statistics.SelectionInference.TwoTimeTests.twoTimeSpectrum n1 n2 w x y) i /
      (n1 : ℝ) :=
  rejection_twoTimeScore_of_mass hi1 hin _ _ (fun _ _ => rfl)

theorem rejection_twoTimeScore_wf {K : ℕ} (N : Fin (K + 1) → ℕ) (s : ℝ)
    (μ0 : Law (Fin (N 0 + 1))) {n1 n2 i : ℕ} (hi1 : 1 ≤ i) (hin : i ≤ n1) :
    rejection (Rhone.Statistics.SelectionInference.TwoTimeWrightFisher.wfTwoTimeSampleLaw N s μ0 n1 n2) (twoTimeScore n1 n2 i) =
    Rhone.Statistics.SelectionInference.TwoTimeTests.twoTimeTest n1 n2
      (Rhone.Statistics.SelectionInference.TwoTimeWrightFisher.wfTwoTimeSpectrum N s μ0 n1 n2) i / (n1 : ℝ) :=
  rejection_twoTimeScore_of_mass hi1 hin _ _ (fun _ _ => rfl)

noncomputable def twoTimeBettingProcess (n1 n2 i : ℕ) (lam : ℝ) :
    ℕ → (ℕ → TwoTimeObs n1 n2) → ℝ :=
  bettingProcess (twoTimeScore n1 n2 i) lam

lemma one_add_mul_nonneg_of_abs_le_one {lam z : ℝ} (hlam : |lam| ≤ 1) (hz : |z| ≤ 1) :
    0 ≤ 1 + lam * z := by
  have hprod : |lam * z| ≤ 1 := by
    rw [abs_mul]
    calc
      |lam| * |z| ≤ 1 * 1 := mul_le_mul hlam hz (abs_nonneg z) (by norm_num)
      _ = 1 := mul_one 1
  linarith [(abs_le.mp hprod).1]

noncomputable def twoTimeBettingTestSupermartingale {ι : Type*} [Fintype ι] {n1 n2 i : ℕ}
    (hi2 : 2 ≤ i) (hin : i ≤ n1) (hn2 : 1 ≤ n2) (w x y : ι → ℝ)
    (hw0 : ∀ k, 0 ≤ w k) (hw1 : ∑ k, w k = 1)
    (hx : ∀ k, 0 ≤ x k ∧ x k ≤ 1) (hy : ∀ k, 0 ≤ y k ∧ y k ≤ 1)
    (hmart : ∀ a : ℝ,
      ∑ k ∈ Finset.univ.filter (fun k => x k = a), w k * y k =
      (∑ k ∈ Finset.univ.filter (fun k => x k = a), w k) * a)
    {lam : ℝ} (hlam : |lam| ≤ 1) :
    TestSupermartingale (coordFiltration (TwoTimeObs n1 n2))
      (iidStreamMeasure (twoTimeLaw n1 n2 w x y hw0 hw1 hx hy)) :=
  bettingProcess_testSupermartingale (twoTimeLaw n1 n2 w x y hw0 hw1 hx hy)
    (twoTimeScore n1 n2 i) lam
    (fun obs => one_add_mul_nonneg_of_abs_le_one hlam
      (abs_twoTimeScore_le_one (by omega) hin hn2 obs))
    (by
      rw [rejection_twoTimeScore (by omega) hin w x y hw0 hw1 hx hy,
        Rhone.Statistics.SelectionInference.TwoTimeTests.twoTimeTest_eq_zero_neutral hi2 hin hn2 w x y hmart,
        zero_div, mul_zero])

noncomputable def twoTimeBettingFiniteEValue {ι : Type*} [Fintype ι] {n1 n2 i : ℕ}
    (hi2 : 2 ≤ i) (hin : i ≤ n1) (hn2 : 1 ≤ n2) (w x y : ι → ℝ)
    (hw0 : ∀ k, 0 ≤ w k) (hw1 : ∑ k, w k = 1)
    (hx : ∀ k, 0 ≤ x k ∧ x k ≤ 1) (hy : ∀ k, 0 ≤ y k ∧ y k ≤ 1)
    (hmart : ∀ a : ℝ,
      ∑ k ∈ Finset.univ.filter (fun k => x k = a), w k * y k =
      (∑ k ∈ Finset.univ.filter (fun k => x k = a), w k) * a)
    {lam : ℝ} (hlam : |lam| ≤ 1) (L : ℕ) :
    FiniteEValue (iid (twoTimeLaw n1 n2 w x y hw0 hw1 hx hy) L) :=
  bettingProcess_finiteEValue (twoTimeLaw n1 n2 w x y hw0 hw1 hx hy)
    (twoTimeScore n1 n2 i) lam L
    (fun obs => one_add_mul_nonneg_of_abs_le_one hlam
      (abs_twoTimeScore_le_one (by omega) hin hn2 obs))
    (by
      rw [rejection_twoTimeScore (by omega) hin w x y hw0 hw1 hx hy,
        Rhone.Statistics.SelectionInference.TwoTimeTests.twoTimeTest_eq_zero_neutral hi2 hin hn2 w x y hmart,
        zero_div, mul_zero])

theorem twoTimeBetting_composite_null_valid {ι : Type*} [Fintype ι] {n1 n2 i : ℕ}
    (hi2 : 2 ≤ i) (hin : i ≤ n1) (hn2 : 1 ≤ n2) (w x y : ι → ℝ)
    (hw0 : ∀ k, 0 ≤ w k) (hw1 : ∑ k, w k = 1)
    (hx : ∀ k, 0 ≤ x k ∧ x k ≤ 1) (hy : ∀ k, 0 ≤ y k ∧ y k ≤ 1)
    (hmart : ∀ a : ℝ,
      ∑ k ∈ Finset.univ.filter (fun k => x k = a), w k * y k =
      (∑ k ∈ Finset.univ.filter (fun k => x k = a), w k) * a)
    {lam : ℝ} (hlam : |lam| ≤ 1) :
    let Q := twoTimeLaw n1 n2 w x y hw0 hw1 hx hy
    (∀ {α : ℝ}, 0 < α →
      (iidStreamMeasure Q).real
        {ω | ∃ t : ℕ, 1 / α ≤ twoTimeBettingProcess n1 n2 i lam t ω} ≤ α) ∧
    (∀ (τ : (ℕ → TwoTimeObs n1 n2) → ℕ) {α : ℝ}, 0 < α →
      (iidStreamMeasure Q).real
        {ω | 1 / α ≤ twoTimeBettingProcess n1 n2 i lam (τ ω) ω} ≤ α) ∧
    (∀ L : ℕ, rejection (iid Q L) (bettingFiniteVal (twoTimeScore n1 n2 i) lam L) = 1) := by
  intro Q
  let M := twoTimeBettingTestSupermartingale hi2 hin hn2 w x y hw0 hw1 hx hy hmart hlam
  refine ⟨fun {_α} hα => supermartingale_anytime_ville M hα,
    fun τ {_α} hα => supermartingale_anytime_ville_stopped M τ hα, fun L => ?_⟩
  refine bettingProcess_finite_expect_eq_one Q (twoTimeScore n1 n2 i) lam L ?_
  rw [rejection_twoTimeScore (by omega) hin w x y hw0 hw1 hx hy,
    Rhone.Statistics.SelectionInference.TwoTimeTests.twoTimeTest_eq_zero_neutral hi2 hin hn2 w x y hmart, zero_div]

theorem twoTimeBetting_pos_log_growth_submartingale {ι : Type*} [Fintype ι] {n1 n2 i : ℕ}
    (hi2 : 2 ≤ i) (hin : i ≤ n1) (hn2 : 1 ≤ n2) (w x y : ι → ℝ)
    (hw0 : ∀ k, 0 ≤ w k) (hw1 : ∑ k, w k = 1)
    (hx : ∀ k, 0 ≤ x k ∧ x k ≤ 1) (hy : ∀ k, 0 ≤ y k ∧ y k ≤ 1)
    (hsub : ∀ a ∈ Set.Ioo (0 : ℝ) 1,
      (∑ k ∈ Finset.univ.filter (fun k => x k = a), w k) * a ≤
      ∑ k ∈ Finset.univ.filter (fun k => x k = a), w k * y k)
    (htop : ∑ k ∈ Finset.univ.filter (fun k => x k = 1), w k ≤
      ∑ k ∈ Finset.univ.filter (fun k => x k = 1), w k * y k)
    (hstrict : ∃ a0 ∈ Set.Ioo (0 : ℝ) 1,
      (∑ k ∈ Finset.univ.filter (fun k => x k = a0), w k) * a0 <
      ∑ k ∈ Finset.univ.filter (fun k => x k = a0), w k * y k) :
    let Q := twoTimeLaw n1 n2 w x y hw0 hw1 hx hy
    let μ := rejection Q (twoTimeScore n1 n2 i)
    let lam := μ / 2
    μ < 0 ∧ |lam| ≤ 1 ∧
    (∀ obs, 0 < 1 + lam * twoTimeScore n1 n2 i obs) ∧
    0 < μ ^ 2 / 4 ∧
    μ ^ 2 / 4 ≤ rejection Q (fun obs => Real.log (1 + lam * twoTimeScore n1 n2 i obs)) ∧
    ∀ L : ℕ, (L : ℝ) * (μ ^ 2 / 4) ≤
      rejection (iid Q L)
        (fun ω => Real.log (bettingFiniteVal (twoTimeScore n1 n2 i) lam L ω)) := by
  intro Q μ lam
  have htest_neg : Rhone.Statistics.SelectionInference.TwoTimeTests.twoTimeTest n1 n2
      (Rhone.Statistics.SelectionInference.TwoTimeTests.twoTimeSpectrum n1 n2 w x y) i < 0 :=
    Rhone.Statistics.SelectionInference.TwoTimeWrightFisher.twoTimeTest_neg_of_submartingale hi2 hin hn2 w x y hx hsub htop hstrict
  have hn1pos : (0 : ℝ) < (n1 : ℝ) := by exact_mod_cast (by omega : 0 < n1)
  have hμ_neg : μ < 0 := by
    dsimp only [μ, Q]
    rw [rejection_twoTimeScore (by omega) hin w x y hw0 hw1 hx hy]
    exact div_neg_of_neg_of_pos htest_neg hn1pos
  have hZ : ∀ obs, |twoTimeScore n1 n2 i obs| ≤ 1 :=
    abs_twoTimeScore_le_one (by omega) hin hn2
  have hkelly := bettingProcess_kelly_log_growth Q hZ hμ_neg.ne
  have hlam : |lam| ≤ 1 := by
    have hμ_abs : |μ| ≤ 1 := abs_rejection_le_one Q hZ
    dsimp only [lam]
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  exact ⟨hμ_neg, hlam, fun obs => (hkelly.1 obs).2, hkelly.2.1, hkelly.2.2.1, hkelly.2.2.2⟩

noncomputable def wfTwoTimeBettingTestSupermartingale {K : ℕ} (N : Fin (K + 1) → ℕ)
    (hN : ∀ t, 0 < N t) (μ0 : Law (Fin (N 0 + 1))) {n1 n2 i : ℕ}
    (hi2 : 2 ≤ i) (hin : i ≤ n1) (hn2 : 1 ≤ n2) {lam : ℝ} (hlam : |lam| ≤ 1) :
    TestSupermartingale (coordFiltration (TwoTimeObs n1 n2))
      (iidStreamMeasure (Rhone.Statistics.SelectionInference.TwoTimeWrightFisher.wfTwoTimeSampleLaw N 0 μ0 n1 n2)) :=
  bettingProcess_testSupermartingale (Rhone.Statistics.SelectionInference.TwoTimeWrightFisher.wfTwoTimeSampleLaw N 0 μ0 n1 n2)
    (twoTimeScore n1 n2 i) lam
    (fun obs => one_add_mul_nonneg_of_abs_le_one hlam
      (abs_twoTimeScore_le_one (by omega) hin hn2 obs))
    (by
      rw [rejection_twoTimeScore_wf N 0 μ0 (by omega) hin,
        Rhone.Statistics.SelectionInference.TwoTimeWrightFisher.wf_twoTimeTest_zero_neutral N hN μ0 hi2 hin hn2,
        zero_div, mul_zero])

noncomputable def wfTwoTimeBettingFiniteEValue {K : ℕ} (N : Fin (K + 1) → ℕ)
    (hN : ∀ t, 0 < N t) (μ0 : Law (Fin (N 0 + 1))) {n1 n2 i : ℕ}
    (hi2 : 2 ≤ i) (hin : i ≤ n1) (hn2 : 1 ≤ n2) {lam : ℝ} (hlam : |lam| ≤ 1) (L : ℕ) :
    FiniteEValue (iid (Rhone.Statistics.SelectionInference.TwoTimeWrightFisher.wfTwoTimeSampleLaw N 0 μ0 n1 n2) L) :=
  bettingProcess_finiteEValue (Rhone.Statistics.SelectionInference.TwoTimeWrightFisher.wfTwoTimeSampleLaw N 0 μ0 n1 n2)
    (twoTimeScore n1 n2 i) lam L
    (fun obs => one_add_mul_nonneg_of_abs_le_one hlam
      (abs_twoTimeScore_le_one (by omega) hin hn2 obs))
    (by
      rw [rejection_twoTimeScore_wf N 0 μ0 (by omega) hin,
        Rhone.Statistics.SelectionInference.TwoTimeWrightFisher.wf_twoTimeTest_zero_neutral N hN μ0 hi2 hin hn2,
        zero_div, mul_zero])

theorem wfTwoTimeBetting_composite_null_valid {K : ℕ} (N : Fin (K + 1) → ℕ)
    (hN : ∀ t, 0 < N t) (μ0 : Law (Fin (N 0 + 1))) {n1 n2 i : ℕ}
    (hi2 : 2 ≤ i) (hin : i ≤ n1) (hn2 : 1 ≤ n2) {lam : ℝ} (hlam : |lam| ≤ 1) :
    let Q := Rhone.Statistics.SelectionInference.TwoTimeWrightFisher.wfTwoTimeSampleLaw N 0 μ0 n1 n2
    (∀ {α : ℝ}, 0 < α →
      (iidStreamMeasure Q).real
        {ω | ∃ t : ℕ, 1 / α ≤ twoTimeBettingProcess n1 n2 i lam t ω} ≤ α) ∧
    (∀ (τ : (ℕ → TwoTimeObs n1 n2) → ℕ) {α : ℝ}, 0 < α →
      (iidStreamMeasure Q).real
        {ω | 1 / α ≤ twoTimeBettingProcess n1 n2 i lam (τ ω) ω} ≤ α) ∧
    (∀ L : ℕ, rejection (iid Q L) (bettingFiniteVal (twoTimeScore n1 n2 i) lam L) = 1) := by
  intro Q
  let M := wfTwoTimeBettingTestSupermartingale N hN μ0 hi2 hin hn2 hlam
  refine ⟨fun {_α} hα => supermartingale_anytime_ville M hα,
    fun τ {_α} hα => supermartingale_anytime_ville_stopped M τ hα, fun L => ?_⟩
  refine bettingProcess_finite_expect_eq_one Q (twoTimeScore n1 n2 i) lam L ?_
  rw [rejection_twoTimeScore_wf N 0 μ0 (by omega) hin,
    Rhone.Statistics.SelectionInference.TwoTimeWrightFisher.wf_twoTimeTest_zero_neutral N hN μ0 hi2 hin hn2, zero_div]

theorem wfTwoTimeBetting_pos_log_growth_selected {K : ℕ} (N : Fin (K + 1) → ℕ)
    (hN : ∀ t, 0 < N t) (hK : 1 ≤ K) {s : ℝ} (hs : 0 < s) (μ0 : Law (Fin (N 0 + 1)))
    (hsupp : ∃ k0 : Fin (N 0 + 1), 0 < μ0.mass k0 ∧ 0 < (k0 : ℕ) ∧ (k0 : ℕ) < N 0)
    {n1 n2 i : ℕ} (hi2 : 2 ≤ i) (hin : i ≤ n1) (hn2 : 1 ≤ n2) :
    let Q := Rhone.Statistics.SelectionInference.TwoTimeWrightFisher.wfTwoTimeSampleLaw N s μ0 n1 n2
    let μ := rejection Q (twoTimeScore n1 n2 i)
    let lam := μ / 2
    μ < 0 ∧ |lam| ≤ 1 ∧
    (∀ obs, 0 < 1 + lam * twoTimeScore n1 n2 i obs) ∧
    0 < μ ^ 2 / 4 ∧
    μ ^ 2 / 4 ≤ rejection Q (fun obs => Real.log (1 + lam * twoTimeScore n1 n2 i obs)) ∧
    ∀ L : ℕ, (L : ℝ) * (μ ^ 2 / 4) ≤
      rejection (iid Q L)
        (fun ω => Real.log (bettingFiniteVal (twoTimeScore n1 n2 i) lam L ω)) := by
  intro Q μ lam
  have htest_neg : Rhone.Statistics.SelectionInference.TwoTimeTests.twoTimeTest n1 n2
      (Rhone.Statistics.SelectionInference.TwoTimeWrightFisher.wfTwoTimeSpectrum N s μ0 n1 n2) i < 0 :=
    Rhone.Statistics.SelectionInference.TwoTimeWrightFisher.wf_twoTimeTest_neg_selected N hN hK hs μ0 hsupp hi2 hin hn2
  have hn1pos : (0 : ℝ) < (n1 : ℝ) := by exact_mod_cast (by omega : 0 < n1)
  have hμ_neg : μ < 0 := by
    dsimp only [μ, Q]
    rw [rejection_twoTimeScore_wf N s μ0 (by omega) hin]
    exact div_neg_of_neg_of_pos htest_neg hn1pos
  have hZ : ∀ obs, |twoTimeScore n1 n2 i obs| ≤ 1 :=
    abs_twoTimeScore_le_one (by omega) hin hn2
  have hkelly := bettingProcess_kelly_log_growth Q hZ hμ_neg.ne
  have hlam : |lam| ≤ 1 := by
    have hμ_abs : |μ| ≤ 1 := abs_rejection_le_one Q hZ
    dsimp only [lam]
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  exact ⟨hμ_neg, hlam, fun obs => (hkelly.1 obs).2, hkelly.2.1, hkelly.2.2.1, hkelly.2.2.2⟩

theorem wfTwoTimeBetting_pos_log_growth_deleterious {K : ℕ} (N : Fin (K + 1) → ℕ)
    (hN : ∀ t, 0 < N t) (hK : 1 ≤ K) {s : ℝ} (hs : s < 0) (μ0 : Law (Fin (N 0 + 1)))
    (hsupp : ∃ k0 : Fin (N 0 + 1), 0 < μ0.mass k0 ∧ 0 < (k0 : ℕ) ∧ (k0 : ℕ) < N 0)
    {n1 n2 i : ℕ} (hi2 : 2 ≤ i) (hin : i ≤ n1) (hn2 : 1 ≤ n2) :
    let Q := Rhone.Statistics.SelectionInference.TwoTimeWrightFisher.wfTwoTimeSampleLaw N s μ0 n1 n2
    let μ := rejection Q (twoTimeScore n1 n2 i)
    let lam := μ / 2
    0 < μ ∧ |lam| ≤ 1 ∧
    (∀ obs, 0 < 1 + lam * twoTimeScore n1 n2 i obs) ∧
    0 < μ ^ 2 / 4 ∧
    μ ^ 2 / 4 ≤ rejection Q (fun obs => Real.log (1 + lam * twoTimeScore n1 n2 i obs)) ∧
    ∀ L : ℕ, (L : ℝ) * (μ ^ 2 / 4) ≤
      rejection (iid Q L)
        (fun ω => Real.log (bettingFiniteVal (twoTimeScore n1 n2 i) lam L ω)) := by
  intro Q μ lam
  have htest_pos : 0 < Rhone.Statistics.SelectionInference.TwoTimeTests.twoTimeTest n1 n2
      (Rhone.Statistics.SelectionInference.TwoTimeWrightFisher.wfTwoTimeSpectrum N s μ0 n1 n2) i :=
    Rhone.Statistics.SelectionInference.TwoTimeWrightFisher.wf_twoTimeTest_pos_neg_selected N hN hK hs μ0 hsupp hi2 hin hn2
  have hn1pos : (0 : ℝ) < (n1 : ℝ) := by exact_mod_cast (by omega : 0 < n1)
  have hμ_pos : 0 < μ := by
    dsimp only [μ, Q]
    rw [rejection_twoTimeScore_wf N s μ0 (by omega) hin]
    exact div_pos htest_pos hn1pos
  have hZ : ∀ obs, |twoTimeScore n1 n2 i obs| ≤ 1 :=
    abs_twoTimeScore_le_one (by omega) hin hn2
  have hkelly := bettingProcess_kelly_log_growth Q hZ hμ_pos.ne'
  have hlam : |lam| ≤ 1 := by
    have hμ_abs : |μ| ≤ 1 := abs_rejection_le_one Q hZ
    dsimp only [lam]
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  exact ⟨hμ_pos, hlam, fun obs => (hkelly.1 obs).2, hkelly.2.1, hkelly.2.2.1, hkelly.2.2.2⟩

end TwoTimeBetting

section TreeBalanceBetting

noncomputable def treeBalanceScore (b : Bool) : ℝ :=
  if b then 2 / 3 else -(1 / 3)

theorem abs_treeBalanceScore_le_one (b : Bool) : |treeBalanceScore b| ≤ 1 := by
  cases b <;> unfold treeBalanceScore <;> norm_num

theorem one_add_treeBalanceScore_nonneg {lam : ℝ} (hlo : -(3 / 2 : ℝ) ≤ lam) (hhi : lam ≤ 3)
    (b : Bool) : 0 ≤ 1 + lam * treeBalanceScore b := by
  cases b <;> simp only [treeBalanceScore, ↓reduceIte, Bool.false_eq_true] <;> linarith

noncomputable def treeBalanceLaw (p_bal : ℝ) (hp0 : 0 ≤ p_bal) (hp1 : p_bal ≤ 1) : Law Bool where
  mass b := if b then p_bal else 1 - p_bal
  nonneg b := by cases b <;> simp only [↓reduceIte, Bool.false_eq_true] <;> linarith
  total := by
    rw [Fintype.sum_bool]
    simp

theorem rejection_treeBalanceScore (p_bal : ℝ) (hp0 : 0 ≤ p_bal) (hp1 : p_bal ≤ 1) :
    rejection (treeBalanceLaw p_bal hp0 hp1) treeBalanceScore = p_bal - 1 / 3 := by
  unfold rejection treeBalanceLaw treeBalanceScore
  rw [Fintype.sum_bool]
  simp only [↓reduceIte, Bool.false_eq_true]
  ring

noncomputable def treeBalanceBettingProcess (lam : ℝ) : ℕ → (ℕ → Bool) → ℝ :=
  bettingProcess treeBalanceScore lam

noncomputable def treeBalanceBettingTestSupermartingale {p_bal : ℝ}
    (hp0 : 0 ≤ p_bal) (hp1 : p_bal ≤ 1) (hp_eq : p_bal = 1 / 3)
    {lam : ℝ} (hlo : -(3 / 2 : ℝ) ≤ lam) (hhi : lam ≤ 3) :
    TestSupermartingale (coordFiltration Bool)
      (iidStreamMeasure (treeBalanceLaw p_bal hp0 hp1)) :=
  bettingProcess_testSupermartingale (treeBalanceLaw p_bal hp0 hp1) treeBalanceScore lam
    (one_add_treeBalanceScore_nonneg hlo hhi)
    (by rw [rejection_treeBalanceScore, hp_eq]; norm_num)

noncomputable def treeBalanceBettingFiniteEValue {p_bal : ℝ}
    (hp0 : 0 ≤ p_bal) (hp1 : p_bal ≤ 1) (hp_eq : p_bal = 1 / 3)
    {lam : ℝ} (hlo : -(3 / 2 : ℝ) ≤ lam) (hhi : lam ≤ 3) (L : ℕ) :
    FiniteEValue (iid (treeBalanceLaw p_bal hp0 hp1) L) :=
  bettingProcess_finiteEValue (treeBalanceLaw p_bal hp0 hp1) treeBalanceScore lam L
    (one_add_treeBalanceScore_nonneg hlo hhi)
    (by rw [rejection_treeBalanceScore, hp_eq]; norm_num)

theorem treeBalanceBetting_composite_null_valid (p : Rhone.Statistics.SelectionInference.TwoTimeTests.TwoStepBinary → ℝ)
    (h3 : ∀ (e : Rhone.Statistics.SelectionInference.TwoTimeTests.Pair4) (k : Fin 4) (hk : k ∉ e.1),
      p ⟨(e, some k), fun k' hk' => by cases hk'; exact hk⟩ =
      p ⟨(e, none), fun _ hk' => by cases hk'⟩)
    (hpos : 0 < Rhone.Statistics.SelectionInference.TwoTimeTests.totalBinaryProb p)
    {lam : ℝ} (hlo : -(3 / 2 : ℝ) ≤ lam) (hhi : lam ≤ 3) :
    have hp_eq : Rhone.Statistics.SelectionInference.TwoTimeTests.balancedProb p / Rhone.Statistics.SelectionInference.TwoTimeTests.totalBinaryProb p = 1 / 3 :=
      Rhone.Statistics.SelectionInference.TwoTimeTests.exchangeable_balanced_prob_eq_one_third p h3 hpos
    let Q := treeBalanceLaw
      (Rhone.Statistics.SelectionInference.TwoTimeTests.balancedProb p / Rhone.Statistics.SelectionInference.TwoTimeTests.totalBinaryProb p)
      (by linarith) (by linarith)
    (∀ {α : ℝ}, 0 < α →
      (iidStreamMeasure Q).real
        {ω | ∃ t : ℕ, 1 / α ≤ treeBalanceBettingProcess lam t ω} ≤ α) ∧
    (∀ (τ : (ℕ → Bool) → ℕ) {α : ℝ}, 0 < α →
      (iidStreamMeasure Q).real
        {ω | 1 / α ≤ treeBalanceBettingProcess lam (τ ω) ω} ≤ α) ∧
    (∀ L : ℕ, rejection (iid Q L) (bettingFiniteVal treeBalanceScore lam L) = 1) := by
  intro hp_eq Q
  let M := treeBalanceBettingTestSupermartingale (by linarith) (by linarith) hp_eq hlo hhi
  refine ⟨fun {_α} hα => supermartingale_anytime_ville M hα,
    fun τ {_α} hα => supermartingale_anytime_ville_stopped M τ hα, fun L => ?_⟩
  refine bettingProcess_finite_expect_eq_one Q treeBalanceScore lam L ?_
  rw [rejection_treeBalanceScore, hp_eq]
  norm_num

theorem treeBalanceBetting_mixture_composite_null_valid {ι : Type*} [Fintype ι]
    (w : ι → ℝ) (p : ι → Rhone.Statistics.SelectionInference.TwoTimeTests.TwoStepBinary → ℝ)
    (hcomp : ∀ r, 3 * Rhone.Statistics.SelectionInference.TwoTimeTests.balancedProb (p r) = Rhone.Statistics.SelectionInference.TwoTimeTests.totalBinaryProb (p r))
    (hpos : 0 < Rhone.Statistics.SelectionInference.TwoTimeTests.totalBinaryProb (fun o => ∑ r, w r * p r o))
    {lam : ℝ} (hlo : -(3 / 2 : ℝ) ≤ lam) (hhi : lam ≤ 3) :
    have hp_eq :
        Rhone.Statistics.SelectionInference.TwoTimeTests.balancedProb (fun o => ∑ r, w r * p r o) /
        Rhone.Statistics.SelectionInference.TwoTimeTests.totalBinaryProb (fun o => ∑ r, w r * p r o) = 1 / 3 :=
      Rhone.Statistics.SelectionInference.TwoTimeTests.exchangeable_mixture_balanced_prob_eq_one_third w p hcomp hpos
    let Q := treeBalanceLaw
      (Rhone.Statistics.SelectionInference.TwoTimeTests.balancedProb (fun o => ∑ r, w r * p r o) /
       Rhone.Statistics.SelectionInference.TwoTimeTests.totalBinaryProb (fun o => ∑ r, w r * p r o))
      (by linarith) (by linarith)
    (∀ {α : ℝ}, 0 < α →
      (iidStreamMeasure Q).real
        {ω | ∃ t : ℕ, 1 / α ≤ treeBalanceBettingProcess lam t ω} ≤ α) ∧
    (∀ (τ : (ℕ → Bool) → ℕ) {α : ℝ}, 0 < α →
      (iidStreamMeasure Q).real
        {ω | 1 / α ≤ treeBalanceBettingProcess lam (τ ω) ω} ≤ α) ∧
    (∀ L : ℕ, rejection (iid Q L) (bettingFiniteVal treeBalanceScore lam L) = 1) := by
  intro hp_eq Q
  let M := treeBalanceBettingTestSupermartingale (by linarith) (by linarith) hp_eq hlo hhi
  refine ⟨fun {_α} hα => supermartingale_anytime_ville M hα,
    fun τ {_α} hα => supermartingale_anytime_ville_stopped M τ hα, fun L => ?_⟩
  refine bettingProcess_finite_expect_eq_one Q treeBalanceScore lam L ?_
  rw [rejection_treeBalanceScore, hp_eq]
  norm_num

theorem treeBalanceBetting_pos_log_growth {p_bal : ℝ} (hp0 : 0 ≤ p_bal) (hp1 : p_bal ≤ 1)
    (hne : p_bal ≠ 1 / 3) :
    let Q := treeBalanceLaw p_bal hp0 hp1
    let lam := (p_bal - 1 / 3) / 2
    (-(3 / 2 : ℝ) ≤ lam ∧ lam ≤ 3) ∧
    (∀ b, 0 < 1 + lam * treeBalanceScore b) ∧
    0 < (p_bal - 1 / 3) ^ 2 / 4 ∧
    (p_bal - 1 / 3) ^ 2 / 4 ≤ rejection Q (fun b => Real.log (1 + lam * treeBalanceScore b)) ∧
    ∀ L : ℕ, (L : ℝ) * ((p_bal - 1 / 3) ^ 2 / 4) ≤
      rejection (iid Q L) (fun ω => Real.log (bettingFiniteVal treeBalanceScore lam L ω)) := by
  intro Q lam
  have hμ : rejection Q treeBalanceScore = p_bal - 1 / 3 :=
    rejection_treeBalanceScore p_bal hp0 hp1
  have hμ_ne : rejection Q treeBalanceScore ≠ 0 := by
    rw [hμ]
    exact sub_ne_zero.mpr hne
  have hkelly := bettingProcess_kelly_log_growth Q abs_treeBalanceScore_le_one hμ_ne
  rw [hμ] at hkelly
  refine ⟨⟨by dsimp only [lam]; linarith, by dsimp only [lam]; linarith⟩,
    fun b => (hkelly.1 b).2, hkelly.2.1, hkelly.2.2.1, hkelly.2.2.2⟩

lemma island_V4_mem_unit {M : ℝ} (hM : 0 < M) (s : Rhone.Statistics.SelectionInference.TwoTimeTests.IslandBalanceSol M) :
    0 ≤ s.V4 ∧ s.V4 ≤ 1 := by
  have hV4 := (Rhone.Statistics.SelectionInference.TwoTimeTests.island_balance_unique hM s).2.2.1
  have hQ : 0 < Rhone.Statistics.SelectionInference.TwoTimeTests.islandQ M := by
    unfold Rhone.Statistics.SelectionInference.TwoTimeTests.islandQ; positivity
  have hQ_gt : 2 * M < Rhone.Statistics.SelectionInference.TwoTimeTests.islandQ M := by
    unfold Rhone.Statistics.SelectionInference.TwoTimeTests.islandQ; nlinarith
  have hfrac_pos : 0 < 2 * M / (3 * Rhone.Statistics.SelectionInference.TwoTimeTests.islandQ M) := by positivity
  have hfrac_lt : 2 * M / (3 * Rhone.Statistics.SelectionInference.TwoTimeTests.islandQ M) < 1 / 3 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith
  rw [hV4]
  exact ⟨by linarith, by linarith⟩

lemma island_stationary_mem_unit {M : ℝ} (hM : 0 < M)
    (s : Rhone.Statistics.SelectionInference.TwoTimeTests.IslandBalanceSol M) :
    0 ≤ s.stationary ∧ s.stationary ≤ 1 := by
  have hstat := Rhone.Statistics.SelectionInference.TwoTimeTests.symmetric_island_pbal_stationary hM s
  have hQ : 0 < Rhone.Statistics.SelectionInference.TwoTimeTests.islandQ M := by
    unfold Rhone.Statistics.SelectionInference.TwoTimeTests.islandQ; positivity
  have hQ_large : 4 * M + 3 < 8 * Rhone.Statistics.SelectionInference.TwoTimeTests.islandQ M := by
    unfold Rhone.Statistics.SelectionInference.TwoTimeTests.islandQ; nlinarith
  have hfrac_lt : (4 * M + 3) / (12 * Rhone.Statistics.SelectionInference.TwoTimeTests.islandQ M) < 2 / 3 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith
  exact ⟨by linarith [hstat.2], by linarith [hstat.1]⟩

theorem treeBalanceBetting_island_power {M : ℝ} (hM : 0 < M)
    (s : Rhone.Statistics.SelectionInference.TwoTimeTests.IslandBalanceSol M) :
    have hV4_unit := island_V4_mem_unit hM s
    have hstat_unit := island_stationary_mem_unit hM s
    let Q_one := treeBalanceLaw s.V4 hV4_unit.1 hV4_unit.2
    let Q_stat := treeBalanceLaw s.stationary hstat_unit.1 hstat_unit.2
    let lam_one := (s.V4 - 1 / 3) / 2
    let lam_stat := (s.stationary - 1 / 3) / 2
    (0 < M ^ 2 / (9 * (Rhone.Statistics.SelectionInference.TwoTimeTests.islandQ M) ^ 2) ∧
      M ^ 2 / (9 * (Rhone.Statistics.SelectionInference.TwoTimeTests.islandQ M) ^ 2) ≤
        rejection Q_one (fun b => Real.log (1 + lam_one * treeBalanceScore b))) ∧
    (0 < (4 * M + 3) ^ 2 / (576 * (Rhone.Statistics.SelectionInference.TwoTimeTests.islandQ M) ^ 2) ∧
      (4 * M + 3) ^ 2 / (576 * (Rhone.Statistics.SelectionInference.TwoTimeTests.islandQ M) ^ 2) ≤
        rejection Q_stat (fun b => Real.log (1 + lam_stat * treeBalanceScore b))) := by
  intro hV4_unit hstat_unit Q_one Q_stat lam_one lam_stat
  have hne := Rhone.Statistics.SelectionInference.TwoTimeTests.symmetric_island_pbal_ne_one_third hM s
  have h1 := treeBalanceBetting_pos_log_growth hV4_unit.1 hV4_unit.2 hne.1
  have h2 := treeBalanceBetting_pos_log_growth hstat_unit.1 hstat_unit.2 hne.2
  have hQne : Rhone.Statistics.SelectionInference.TwoTimeTests.islandQ M ≠ 0 := by
    have hQ : 0 < Rhone.Statistics.SelectionInference.TwoTimeTests.islandQ M := by
      unfold Rhone.Statistics.SelectionInference.TwoTimeTests.islandQ; positivity
    exact hQ.ne'
  have heq1 : (s.V4 - 1 / 3) ^ 2 / 4 = M ^ 2 / (9 * (Rhone.Statistics.SelectionInference.TwoTimeTests.islandQ M) ^ 2) := by
    rw [(Rhone.Statistics.SelectionInference.TwoTimeTests.symmetric_island_pbal_one_deme hM s).1]
    field_simp [hQne]
    ring
  have heq2 : (s.stationary - 1 / 3) ^ 2 / 4 =
      (4 * M + 3) ^ 2 / (576 * (Rhone.Statistics.SelectionInference.TwoTimeTests.islandQ M) ^ 2) := by
    rw [(Rhone.Statistics.SelectionInference.TwoTimeTests.symmetric_island_pbal_stationary hM s).1]
    field_simp [hQne]
    ring
  rw [heq1] at h1
  rw [heq2] at h2
  exact ⟨⟨h1.2.2.1, h1.2.2.2.1⟩, ⟨h2.2.2.1, h2.2.2.2.1⟩⟩

theorem treeBalanceBetting_seedBank_power (s : Rhone.Statistics.SelectionInference.TwoTimeTests.SeedBankBalanceSol) :
    have hx4_eq : s.x4 = 7 / 23 := Rhone.Statistics.SelectionInference.TwoTimeTests.seed_bank_pbal_active s
    have hst_eq : s.stationary = 49 / 184 := Rhone.Statistics.SelectionInference.TwoTimeTests.seed_bank_pbal_stationary s
    let Q_act := treeBalanceLaw s.x4 (by linarith) (by linarith)
    let Q_stat := treeBalanceLaw s.stationary (by linarith) (by linarith)
    let lam_act := (s.x4 - 1 / 3) / 2
    let lam_stat := (s.stationary - 1 / 3) / 2
    ((0 : ℝ) < 1 / 4761 ∧
      (1 : ℝ) / 4761 ≤
        rejection Q_act (fun b => Real.log (1 + lam_act * treeBalanceScore b))) ∧
    ((0 : ℝ) < 1369 / 1218816 ∧
      (1369 : ℝ) / 1218816 ≤
        rejection Q_stat (fun b => Real.log (1 + lam_stat * treeBalanceScore b))) := by
  intro hx4_eq hst_eq Q_act Q_stat lam_act lam_stat
  have hne := Rhone.Statistics.SelectionInference.TwoTimeTests.seed_bank_pbal_ne_one_third s
  have h1 := treeBalanceBetting_pos_log_growth (p_bal := s.x4) (by linarith) (by linarith) hne.1
  have h2 := treeBalanceBetting_pos_log_growth (p_bal := s.stationary)
    (by linarith) (by linarith) hne.2
  have heq1 : (s.x4 - 1 / 3) ^ 2 / 4 = 1 / 4761 := by
    rw [hx4_eq]; norm_num
  have heq2 : (s.stationary - 1 / 3) ^ 2 / 4 = 1369 / 1218816 := by
    rw [hst_eq]; norm_num
  rw [heq1] at h1
  rw [heq2] at h2
  exact ⟨⟨h1.2.2.1, h1.2.2.2.1⟩, ⟨h2.2.2.1, h2.2.2.2.1⟩⟩

private lemma bernoulliLaw_eq_treeBalanceLaw (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    Rhone.Statistics.FourLineageCoalescentChains.bernoulliLaw p hp0 hp1 = treeBalanceLaw p hp0 hp1 :=
  rfl

theorem treeBalanceBetting_exchangeable_null_valid
    (G : Rhone.Statistics.FourLineageCoalescentChains.ExchangeableCoalescentGen)
    (hq4 : ∃ e : Rhone.Statistics.SelectionInference.TwoTimeTests.Pair4, 0 < G.q4 e)
    (hq3 : ∃ i j : Fin 3, i ≠ j ∧ 0 < G.q3 i j)
    {lam : ℝ} (hlo : -(3 / 2 : ℝ) ≤ lam) (hhi : lam ≤ 3) :
    have hp_eq :
        Rhone.Statistics.SelectionInference.TwoTimeTests.balancedProb (Rhone.Statistics.FourLineageCoalescentChains.twoStepJumpProb G) /
        Rhone.Statistics.SelectionInference.TwoTimeTests.totalBinaryProb (Rhone.Statistics.FourLineageCoalescentChains.twoStepJumpProb G) = 1 / 3 :=
      Rhone.Statistics.FourLineageCoalescentChains.xiCoalescent_balanced_prob_eq_one_third G hq4 hq3
    let Q := Rhone.Statistics.FourLineageCoalescentChains.bernoulliLaw
      (Rhone.Statistics.SelectionInference.TwoTimeTests.balancedProb (Rhone.Statistics.FourLineageCoalescentChains.twoStepJumpProb G) /
       Rhone.Statistics.SelectionInference.TwoTimeTests.totalBinaryProb (Rhone.Statistics.FourLineageCoalescentChains.twoStepJumpProb G))
      (by linarith) (by linarith)
    (∀ {α : ℝ}, 0 < α →
      (iidStreamMeasure Q).real
        {ω | ∃ t : ℕ, 1 / α ≤ treeBalanceBettingProcess lam t ω} ≤ α) ∧
    (∀ (τ : (ℕ → Bool) → ℕ) {α : ℝ}, 0 < α →
      (iidStreamMeasure Q).real
        {ω | 1 / α ≤ treeBalanceBettingProcess lam (τ ω) ω} ≤ α) ∧
    (∀ L : ℕ, rejection (iid Q L) (bettingFiniteVal treeBalanceScore lam L) = 1) := by
  intro hp_eq Q
  let M := treeBalanceBettingTestSupermartingale (by linarith) (by linarith) hp_eq hlo hhi
  refine ⟨fun {_α} hα => supermartingale_anytime_ville M hα,
    fun τ {_α} hα => supermartingale_anytime_ville_stopped M τ hα, fun L => ?_⟩
  refine bettingProcess_finite_expect_eq_one Q treeBalanceScore lam L ?_
  dsimp only [Q]
  rw [bernoulliLaw_eq_treeBalanceLaw, rejection_treeBalanceScore, hp_eq]
  norm_num

theorem treeBalanceBetting_islandCTMC_power {M : ℝ} (hM : 0 < M) :
    let Q_one := Rhone.Statistics.FourLineageCoalescentChains.islandTreeShapeLaw M hM .s4_40
    let Q_stat := Rhone.Statistics.FourLineageCoalescentChains.islandStationaryTreeShapeLaw M hM
    let lam_one := (Rhone.Statistics.FourLineageCoalescentChains.islandHittingProb M .s4_40 - 1 / 3) / 2
    let lam_stat := (Rhone.Statistics.FourLineageCoalescentChains.islandStationaryBalancedProb M - 1 / 3) / 2
    (0 < M ^ 2 / (9 * (Rhone.Statistics.SelectionInference.TwoTimeTests.islandQ M) ^ 2) ∧
      M ^ 2 / (9 * (Rhone.Statistics.SelectionInference.TwoTimeTests.islandQ M) ^ 2) ≤
        rejection Q_one (fun b => Real.log (1 + lam_one * treeBalanceScore b)) ∧
      ∀ L : ℕ, (L : ℝ) * (M ^ 2 / (9 * (Rhone.Statistics.SelectionInference.TwoTimeTests.islandQ M) ^ 2)) ≤
        rejection (iid Q_one L)
          (fun ω => Real.log (bettingFiniteVal treeBalanceScore lam_one L ω))) ∧
    (0 < (4 * M + 3) ^ 2 / (576 * (Rhone.Statistics.SelectionInference.TwoTimeTests.islandQ M) ^ 2) ∧
      (4 * M + 3) ^ 2 / (576 * (Rhone.Statistics.SelectionInference.TwoTimeTests.islandQ M) ^ 2) ≤
        rejection Q_stat (fun b => Real.log (1 + lam_stat * treeBalanceScore b)) ∧
      ∀ L : ℕ, (L : ℝ) * ((4 * M + 3) ^ 2 / (576 * (Rhone.Statistics.SelectionInference.TwoTimeTests.islandQ M) ^ 2)) ≤
        rejection (iid Q_stat L)
          (fun ω => Real.log (bettingFiniteVal treeBalanceScore lam_stat L ω))) := by
  intro Q_one Q_stat lam_one lam_stat
  have hprop := Rhone.Statistics.FourLineageCoalescentChains.islandCTMC_hittingProb_properties hM
    (Rhone.Statistics.FourLineageCoalescentChains.islandHittingProb_harmonic hM) rfl rfl
  have hone_ne : Rhone.Statistics.FourLineageCoalescentChains.islandHittingProb M .s4_40 ≠ 1 / 3 :=
    hprop.2.1.2.ne
  have hstat_diff : Rhone.Statistics.FourLineageCoalescentChains.islandStationaryBalancedProb M - 1 / 3 =
      (4 * M + 3) / (12 * Rhone.Statistics.SelectionInference.TwoTimeTests.islandQ M) := hprop.2.2.1
  have hstat_ne : Rhone.Statistics.FourLineageCoalescentChains.islandStationaryBalancedProb M ≠ 1 / 3 := by
    linarith [hprop.2.2.2]
  have h1 := treeBalanceBetting_pos_log_growth
    (Rhone.Statistics.FourLineageCoalescentChains.islandHittingProb_bounds hM .s4_40).1
    (Rhone.Statistics.FourLineageCoalescentChains.islandHittingProb_bounds hM .s4_40).2 hone_ne
  have h2 := treeBalanceBetting_pos_log_growth
    (Rhone.Statistics.FourLineageCoalescentChains.islandStationaryBalancedProb_bounds hM).1
    (Rhone.Statistics.FourLineageCoalescentChains.islandStationaryBalancedProb_bounds hM).2 hstat_ne
  have hQne : Rhone.Statistics.SelectionInference.TwoTimeTests.islandQ M ≠ 0 := (Rhone.Statistics.SelectionInference.TwoTimeTests.islandQ_pos hM).ne'
  have heq1 : (Rhone.Statistics.FourLineageCoalescentChains.islandHittingProb M .s4_40 - 1 / 3) ^ 2 / 4 =
      M ^ 2 / (9 * (Rhone.Statistics.SelectionInference.TwoTimeTests.islandQ M) ^ 2) := by
    rw [hprop.2.1.1]
    field_simp [hQne]
    ring
  have heq2 : (Rhone.Statistics.FourLineageCoalescentChains.islandStationaryBalancedProb M - 1 / 3) ^ 2 / 4 =
      (4 * M + 3) ^ 2 / (576 * (Rhone.Statistics.SelectionInference.TwoTimeTests.islandQ M) ^ 2) := by
    rw [hstat_diff]
    field_simp [hQne]
    ring
  rw [heq1] at h1
  rw [heq2] at h2
  exact ⟨⟨h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2⟩, ⟨h2.2.2.1, h2.2.2.2.1, h2.2.2.2.2⟩⟩

theorem treeBalanceBetting_seedBankCTMC_power :
    let Q_act := Rhone.Statistics.FourLineageCoalescentChains.seedBankTreeShapeLaw .x4
    let Q_stat := Rhone.Statistics.FourLineageCoalescentChains.seedBankStationaryTreeShapeLaw
    let lam_act := ((7 / 23 : ℝ) - 1 / 3) / 2
    let lam_stat := ((49 / 184 : ℝ) - 1 / 3) / 2
    ((0 : ℝ) < 1 / 4761 ∧
      (1 : ℝ) / 4761 ≤
        rejection Q_act (fun b => Real.log (1 + lam_act * treeBalanceScore b)) ∧
      ∀ L : ℕ, (L : ℝ) * ((1 : ℝ) / 4761) ≤
        rejection (iid Q_act L)
          (fun ω => Real.log (bettingFiniteVal treeBalanceScore lam_act L ω))) ∧
    ((0 : ℝ) < 1369 / 1218816 ∧
      (1369 : ℝ) / 1218816 ≤
        rejection Q_stat (fun b => Real.log (1 + lam_stat * treeBalanceScore b)) ∧
      ∀ L : ℕ, (L : ℝ) * ((1369 : ℝ) / 1218816) ≤
        rejection (iid Q_stat L)
          (fun ω => Real.log (bettingFiniteVal treeBalanceScore lam_stat L ω))) := by
  intro Q_act Q_stat lam_act lam_stat
  have h1 := treeBalanceBetting_pos_log_growth (p_bal := (7 / 23 : ℝ))
    (by norm_num) (by norm_num) (by norm_num)
  have h2 := treeBalanceBetting_pos_log_growth (p_bal := (49 / 184 : ℝ))
    (by norm_num) (by norm_num) (by norm_num)
  have heq1 : ((7 / 23 : ℝ) - 1 / 3) ^ 2 / 4 = 1 / 4761 := by norm_num
  have heq2 : ((49 / 184 : ℝ) - 1 / 3) ^ 2 / 4 = 1369 / 1218816 := by norm_num
  rw [heq1] at h1
  rw [heq2] at h2
  exact ⟨⟨h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2⟩, ⟨h2.2.2.1, h2.2.2.2.1, h2.2.2.2.2⟩⟩

end TreeBalanceBetting

section NoisyStrataBetting

theorem agreement_mem_unit {K : ℕ} {H : Type*} [Fintype H] (E : Channel K H)
    {ℓ : ℝ} (hℓ0 : 0 ≤ ℓ) (hℓ1 : ℓ ≤ 1) :
    0 ≤ agreement E ℓ ∧ agreement E ℓ ≤ 1 := by
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast E.positive
  have hbase0 : 0 ≤ baseline E :=
    Finset.sum_nonneg fun y _ => sq_nonneg _
  have hbase1 : baseline E ≤ 1 := by
    unfold baseline
    calc
      ∑ y : H, (columnMean E y) ^ 2
        ≤ ∑ y : H, columnMean E y := by
            refine Finset.sum_le_sum fun y _ => ?_
            have h0 : 0 ≤ columnMean E y := column_mean_nonneg E y
            have h1 : columnMean E y ≤ 1 := by
              rw [← column_mean_total E]
              exact Finset.single_le_sum (fun y' _ => column_mean_nonneg E y') (Finset.mem_univ y)
            nlinarith
      _ = 1 := column_mean_total E
  have hshared0 : 0 ≤ ∑ y : H, sharedMass E y y := by
    refine Finset.sum_nonneg fun y _ => ?_
    unfold sharedMass
    exact div_nonneg (Finset.sum_nonneg fun i _ => mul_nonneg (E.nonneg i y) (E.nonneg i y))
      hKpos.le
  have hshared1 : ∑ y : H, sharedMass E y y ≤ 1 := by
    unfold sharedMass
    simp_rw [div_eq_mul_inv, ← Finset.sum_mul]
    rw [Finset.sum_comm]
    have hrow : ∀ i : Fin K, ∑ y : H, E.row i y * E.row i y ≤ 1 := by
      intro i
      calc
        ∑ y : H, E.row i y * E.row i y
          ≤ ∑ y : H, E.row i y := by
              refine Finset.sum_le_sum fun y _ => ?_
              have h0 : 0 ≤ E.row i y := E.nonneg i y
              have h1 : E.row i y ≤ 1 := by
                rw [← E.normalized i]
                exact Finset.single_le_sum (fun y' _ => E.nonneg i y') (Finset.mem_univ y)
              nlinarith
        _ = 1 := E.normalized i
    have hsum : ∑ i : Fin K, ∑ y : H, E.row i y * E.row i y ≤ (K : ℝ) := by
      calc
        ∑ i : Fin K, ∑ y : H, E.row i y * E.row i y
          ≤ ∑ _i : Fin K, (1 : ℝ) := Finset.sum_le_sum fun i _ => hrow i
        _ = (K : ℝ) := by simp
    calc
      (∑ i : Fin K, ∑ y : H, E.row i y * E.row i y) * (K : ℝ)⁻¹
        ≤ (K : ℝ) * (K : ℝ)⁻¹ := mul_le_mul_of_nonneg_right hsum (inv_nonneg.mpr hKpos.le)
      _ = 1 := mul_inv_cancel₀ hKpos.ne'
  have hconv : agreement E ℓ = (1 - ℓ) * baseline E + ℓ * ∑ y : H, sharedMass E y y := by
    rw [agreement_formula, retained_variance_formula]
    ring
  rw [hconv]
  exact ⟨by nlinarith, by nlinarith⟩

noncomputable def noisyStrataLaw {K : ℕ} {H : Type*} [Fintype H] (E : Channel K H)
    (ℓ_w ℓ_b : ℝ) (hℓw : 0 ≤ ℓ_w ∧ ℓ_w ≤ 1) (hℓb : 0 ≤ ℓ_b ∧ ℓ_b ≤ 1) :
    Law (Bool × Bool) where
  mass wb :=
    (if wb.1 then agreement E ℓ_w else 1 - agreement E ℓ_w) *
    (if wb.2 then agreement E ℓ_b else 1 - agreement E ℓ_b)
  nonneg wb := by
    have hw := agreement_mem_unit E hℓw.1 hℓw.2
    have hb := agreement_mem_unit E hℓb.1 hℓb.2
    rcases wb with ⟨w, b⟩
    refine mul_nonneg ?_ ?_
    · cases w <;> simp only [↓reduceIte, Bool.false_eq_true] <;> linarith
    · cases b <;> simp only [↓reduceIte, Bool.false_eq_true] <;> linarith
  total := by
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]
    ring

def noisyStrataScore : Bool × Bool → ℝ :=
  fun (w, b) => (if w then 1 else 0) - (if b then 1 else 0)

theorem abs_noisyStrataScore_le_one (wb : Bool × Bool) : |noisyStrataScore wb| ≤ 1 := by
  rcases wb with ⟨w, b⟩
  cases w <;> cases b <;> unfold noisyStrataScore <;> norm_num

theorem rejection_noisyStrataScore {K : ℕ} {H : Type*} [Fintype H] (E : Channel K H)
    (ℓ_w ℓ_b : ℝ) (hℓw : 0 ≤ ℓ_w ∧ ℓ_w ≤ 1) (hℓb : 0 ≤ ℓ_b ∧ ℓ_b ≤ 1) :
    rejection (noisyStrataLaw E ℓ_w ℓ_b hℓw hℓb) noisyStrataScore =
    retainedVariance E * (ℓ_w - ℓ_b) := by
  rw [← agreement_gap E ℓ_w ℓ_b]
  unfold rejection noisyStrataLaw noisyStrataScore
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]
  ring

noncomputable def noisyStrataBettingProcess (lam : ℝ) : ℕ → (ℕ → Bool × Bool) → ℝ :=
  bettingProcess noisyStrataScore lam

noncomputable def noisyStrataBettingTestSupermartingale {K : ℕ} {H : Type*} [Fintype H]
    (E : Channel K H) {ℓ : ℝ} (hℓ : 0 ≤ ℓ ∧ ℓ ≤ 1) {lam : ℝ} (hlam : |lam| ≤ 1) :
    TestSupermartingale (coordFiltration (Bool × Bool))
      (iidStreamMeasure (noisyStrataLaw E ℓ ℓ hℓ hℓ)) :=
  bettingProcess_testSupermartingale (noisyStrataLaw E ℓ ℓ hℓ hℓ) noisyStrataScore lam
    (fun wb => one_add_mul_nonneg_of_abs_le_one hlam (abs_noisyStrataScore_le_one wb))
    (by rw [rejection_noisyStrataScore, sub_self, mul_zero, mul_zero])

noncomputable def noisyStrataBettingFiniteEValue {K : ℕ} {H : Type*} [Fintype H]
    (E : Channel K H) {ℓ : ℝ} (hℓ : 0 ≤ ℓ ∧ ℓ ≤ 1) {lam : ℝ} (hlam : |lam| ≤ 1) (L : ℕ) :
    FiniteEValue (iid (noisyStrataLaw E ℓ ℓ hℓ hℓ) L) :=
  bettingProcess_finiteEValue (noisyStrataLaw E ℓ ℓ hℓ hℓ) noisyStrataScore lam L
    (fun wb => one_add_mul_nonneg_of_abs_le_one hlam (abs_noisyStrataScore_le_one wb))
    (by rw [rejection_noisyStrataScore, sub_self, mul_zero, mul_zero])

theorem noisyStrataBetting_composite_null_valid {K : ℕ} {H : Type*} [Fintype H]
    (E : Channel K H) {ℓ : ℝ} (hℓ : 0 ≤ ℓ ∧ ℓ ≤ 1) {lam : ℝ} (hlam : |lam| ≤ 1) :
    let Q := noisyStrataLaw E ℓ ℓ hℓ hℓ
    (∀ {α : ℝ}, 0 < α →
      (iidStreamMeasure Q).real
        {ω | ∃ t : ℕ, 1 / α ≤ noisyStrataBettingProcess lam t ω} ≤ α) ∧
    (∀ (τ : (ℕ → Bool × Bool) → ℕ) {α : ℝ}, 0 < α →
      (iidStreamMeasure Q).real
        {ω | 1 / α ≤ noisyStrataBettingProcess lam (τ ω) ω} ≤ α) ∧
    (∀ L : ℕ, rejection (iid Q L) (bettingFiniteVal noisyStrataScore lam L) = 1) := by
  intro Q
  let M := noisyStrataBettingTestSupermartingale E hℓ hlam
  refine ⟨fun {_α} hα => supermartingale_anytime_ville M hα,
    fun τ {_α} hα => supermartingale_anytime_ville_stopped M τ hα, fun L => ?_⟩
  refine bettingProcess_finite_expect_eq_one Q noisyStrataScore lam L ?_
  rw [rejection_noisyStrataScore, sub_self, mul_zero]

theorem noisyStrataBetting_pos_log_growth {K : ℕ} {H : Type*} [Fintype H]
    (E : Channel K H) (hE : Informative E)
    {ℓ_w ℓ_b : ℝ} (hℓw : 0 ≤ ℓ_w ∧ ℓ_w ≤ 1) (hℓb : 0 ≤ ℓ_b ∧ ℓ_b ≤ 1) (hne : ℓ_w ≠ ℓ_b) :
    let Q := noisyStrataLaw E ℓ_w ℓ_b hℓw hℓb
    let lam := retainedVariance E * (ℓ_w - ℓ_b) / 2
    |lam| ≤ 1 ∧
    (∀ wb, 0 < 1 + lam * noisyStrataScore wb) ∧
    0 < (retainedVariance E) ^ 2 * (ℓ_w - ℓ_b) ^ 2 / 4 ∧
    (retainedVariance E) ^ 2 * (ℓ_w - ℓ_b) ^ 2 / 4 ≤
      rejection Q (fun wb => Real.log (1 + lam * noisyStrataScore wb)) ∧
    ∀ L : ℕ, (L : ℝ) * ((retainedVariance E) ^ 2 * (ℓ_w - ℓ_b) ^ 2 / 4) ≤
      rejection (iid Q L) (fun ω => Real.log (bettingFiniteVal noisyStrataScore lam L ω)) := by
  intro Q lam
  have hV : 0 < retainedVariance E := (retained_variance_pos_iff E).mpr hE
  have hμ : rejection Q noisyStrataScore = retainedVariance E * (ℓ_w - ℓ_b) :=
    rejection_noisyStrataScore E ℓ_w ℓ_b hℓw hℓb
  have hμ_ne : rejection Q noisyStrataScore ≠ 0 := by
    rw [hμ]
    exact mul_ne_zero hV.ne' (sub_ne_zero.mpr hne)
  have hkelly := bettingProcess_kelly_log_growth Q abs_noisyStrataScore_le_one hμ_ne
  have hμ_abs : |retainedVariance E * (ℓ_w - ℓ_b)| ≤ 1 := by
    rw [← hμ]
    exact abs_rejection_le_one Q abs_noisyStrataScore_le_one
  have hlam : |lam| ≤ 1 := by
    dsimp only [lam]
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hsq : (rejection Q noisyStrataScore) ^ 2 / 4 =
      (retainedVariance E) ^ 2 * (ℓ_w - ℓ_b) ^ 2 / 4 := by
    rw [hμ, mul_pow]
  rw [hμ] at hkelly
  refine ⟨hlam, fun wb => (hkelly.1 wb).2, ?_, ?_, ?_⟩
  · simpa only [mul_pow] using hkelly.2.1
  · simpa only [mul_pow] using hkelly.2.2.1
  · intro L
    simpa only [mul_pow] using hkelly.2.2.2 L

end NoisyStrataBetting

end Rhone.Statistics.EValues
