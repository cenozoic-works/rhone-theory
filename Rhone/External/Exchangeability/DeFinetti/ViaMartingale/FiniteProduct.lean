/-
Copyright (c) 2025 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
/-
Provenance:
  source: https://github.com/cameronfreer/exchangeability
  commit: e0532e59ceff23edab44dda9ab0655debbc9cc22
  path: Exchangeability/DeFinetti/ViaMartingale/FiniteProduct.lean
  license: Apache-2.0
  authors: Cameron Freer
  bib: freer2026_exchangeability_martingale
  declarations: Rhone.Coalescent.External.Exchangeability.DeFinetti.ViaMartingale.finite_product_formula <- Exchangeability.DeFinetti.ViaMartingale.finite_product_formula, [https://github.com/cameronfreer/exchangeability/blob/e0532e59ceff23edab44dda9ab0655debbc9cc22/Exchangeability/DeFinetti/ViaMartingale/FiniteProduct.lean]
    Rhone.Coalescent.External.Exchangeability.DeFinetti.ViaMartingale.lintegral_prod_prob_eq_ofReal_integral <- Exchangeability.DeFinetti.ViaMartingale.lintegral_prod_prob_eq_ofReal_integral, [https://github.com/cameronfreer/exchangeability/blob/e0532e59ceff23edab44dda9ab0655debbc9cc22/Exchangeability/DeFinetti/ViaMartingale/FiniteProduct.lean]
    Rhone.Coalescent.External.Exchangeability.DeFinetti.ViaMartingale.finite_product_formula_strictMono <- Exchangeability.DeFinetti.ViaMartingale.finite_product_formula_strictMono, [https://github.com/cameronfreer/exchangeability/blob/e0532e59ceff23edab44dda9ab0655debbc9cc22/Exchangeability/DeFinetti/ViaMartingale/FiniteProduct.lean]
    Rhone.Coalescent.External.Exchangeability.DeFinetti.ViaMartingale.measure_pi_univ_pi <- Exchangeability.DeFinetti.ViaMartingale.measure_pi_univ_pi, [https://github.com/cameronfreer/exchangeability/blob/e0532e59ceff23edab44dda9ab0655debbc9cc22/Exchangeability/DeFinetti/ViaMartingale/FiniteProduct.lean]
    Rhone.Coalescent.External.Exchangeability.DeFinetti.ViaMartingale.finite_product_formula_id <- Exchangeability.DeFinetti.ViaMartingale.finite_product_formula_id, [https://github.com/cameronfreer/exchangeability/blob/e0532e59ceff23edab44dda9ab0655debbc9cc22/Exchangeability/DeFinetti/ViaMartingale/FiniteProduct.lean]
    Rhone.Coalescent.External.Exchangeability.DeFinetti.ViaMartingale.bind_apply_univ_pi <- Exchangeability.DeFinetti.ViaMartingale.bind_apply_univ_pi [https://github.com/cameronfreer/exchangeability/blob/e0532e59ceff23edab44dda9ab0655debbc9cc22/Exchangeability/DeFinetti/ViaMartingale/FiniteProduct.lean]
  changes: Ported from Lean v4.30.0 to v4.35.0-rc3; wrapped declarations in
    Rhone.Coalescent.External; updated Mathlib proof APIs without changing statements;
    converted to public modules; shortened comments.
Source: freer2026_exchangeability_martingale,
“Exchangeability/DeFinetti/ViaMartingale/FiniteProduct.lean”.
-/
module
public import Mathlib.Probability.ConditionalExpectation
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Rhone.External.Exchangeability.Contractability
public import Rhone.External.Exchangeability.Probability.CondExp
public import Rhone.External.Exchangeability.Probability.Martingale
public import Rhone.External.Exchangeability.Probability.MeasureKernels
public import Rhone.External.Exchangeability.Tail.TailSigma
public import Rhone.External.Exchangeability.DeFinetti.ViaMartingale.ShiftOperations
public import Rhone.External.Exchangeability.DeFinetti.ViaMartingale.FutureFiltration
public import Rhone.External.Exchangeability.DeFinetti.ViaMartingale.CondExpConvergence
public import Rhone.External.Exchangeability.DeFinetti.ViaMartingale.Factorization
public import Rhone.External.Exchangeability.PathSpace.CylinderHelpers
/-! # Imported exchangeability: DeFinetti / ViaMartingale / FiniteProduct -/
@[expose] public section
namespace Rhone.Coalescent.External
noncomputable section
open scoped _root_.MeasureTheory _root_.ProbabilityTheory Topology
open _root_.MeasureTheory _root_.Filter
namespace Exchangeability.DeFinetti.ViaMartingale
open Exchangeability.PathSpace
variable {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
/-- Source: freer2026_exchangeability_martingale,
“Exchangeability/DeFinetti/ViaMartingale/FiniteProduct.lean:
lintegral_prod_prob_eq_ofReal_integral”. -/
lemma lintegral_prod_prob_eq_ofReal_integral
    {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {m : ℕ} (ν : Ω → Measure α) [∀ ω, IsProbabilityMeasure (ν ω)]
    (hν_meas : ∀ B : Set α, MeasurableSet B → Measurable (fun ω => ν ω B))
    (C : Fin m → Set α) (hC : ∀ i, MeasurableSet (C i)) :
    ∫⁻ ω, (∏ i : Fin m, ν ω (C i)) ∂μ
      = ENNReal.ofReal (∫ ω, (∏ i : Fin m, (ν ω (C i)).toReal) ∂μ) := by
  have h_point :
      (fun ω => (∏ i : Fin m, ν ω (C i)))
        = (fun ω => ENNReal.ofReal (∏ i : Fin m, (ν ω (C i)).toReal)) := by
    funext ω
    have hfactor :
        ∀ i : Fin m, ν ω (C i) = ENNReal.ofReal ((ν ω (C i)).toReal) := by
      intro i
      have hle1 : ν ω (C i) ≤ 1 := prob_le_one
      have hfin : ν ω (C i) ≠ ⊤ := ne_of_lt (lt_of_le_of_lt hle1 ENNReal.one_lt_top)
      exact (ENNReal.ofReal_toReal hfin).symm
    rw [Finset.prod_congr rfl (fun i _ => hfactor i)]
    exact (ENNReal.ofReal_prod_of_nonneg (fun i _ => ENNReal.toReal_nonneg)).symm
  rw [h_point]
  have h_nonneg : ∀ᵐ ω ∂μ, 0 ≤ ∏ i : Fin m, (ν ω (C i)).toReal :=
    ae_of_all _ fun _ => Finset.prod_nonneg fun _ _ => ENNReal.toReal_nonneg
  let f : Ω → ℝ := fun ω => ∏ i : Fin m, (ν ω (C i)).toReal
  have h_meas : Measurable f := by
    apply Finset.measurable_prod
    intro i _
    exact Measurable.ennreal_toReal (hν_meas (C i) (hC i))
  have h_integrable : Integrable f μ := by
    refine integrable_of_bounded_on_prob (C := 1) h_meas ?_
    apply ae_of_all μ; intro ω
    have h_nonneg_ω : 0 ≤ f ω :=
      Finset.prod_nonneg (fun i _ => ENNReal.toReal_nonneg (a := ν ω (C i)))
    rw [Real.norm_of_nonneg h_nonneg_ω]
    have h_bound : ∀ i : Fin m, (ν ω (C i)).toReal ≤ 1 := fun i => by
      have h1 : ν ω (C i) ≤ 1 := prob_le_one
      rw [← ENNReal.toReal_one]
      exact (ENNReal.toReal_le_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top h1)
        ENNReal.one_ne_top).mpr h1
    calc f ω ≤ ∏ _i : Fin m, (1 : ℝ) :=
            Finset.prod_le_prod₀ (fun i _ => ENNReal.toReal_nonneg) (fun i _ => h_bound i)
      _ = 1 := Finset.prod_const_one
  symm
  exact ofReal_integral_eq_lintegral_ofReal h_integrable h_nonneg
/-- Source: freer2026_exchangeability_martingale,
“Exchangeability/DeFinetti/ViaMartingale/FiniteProduct.lean: measure_pi_univ_pi”. -/
lemma measure_pi_univ_pi
    {α : Type*} [MeasurableSpace α] [StandardBorelSpace α]
    {m : ℕ} (μi : Fin m → Measure α) [∀ i, SigmaFinite (μi i)]
    (C : Fin m → Set α) :
  (Measure.pi (fun i : Fin m => μi i)) (Set.univ.pi C)
    = ∏ i : Fin m, μi i (C i) :=
  Measure.pi_pi μi C
/-- Source: freer2026_exchangeability_martingale,
“Exchangeability/DeFinetti/ViaMartingale/FiniteProduct.lean: bind_apply_univ_pi”. -/
lemma bind_apply_univ_pi
    {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [StandardBorelSpace α]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {m : ℕ}
    (ν : Ω → Measure α) [∀ ω, IsProbabilityMeasure (ν ω)]
    (hν_meas : ∀ (B : Set α), MeasurableSet B → Measurable (fun ω => ν ω B))
    (C : Fin m → Set α) (hC : ∀ i, MeasurableSet (C i)) :
  (μ.bind (fun ω => Measure.pi (fun _ : Fin m => ν ω))) (Set.univ.pi C)
    = ∫⁻ ω, (∏ i : Fin m, ν ω (C i)) ∂μ := by
  have h_rect_meas : MeasurableSet (Set.univ.pi C) := by
    classical
    exact MeasurableSet.univ_pi hC
  have h_aemeas : AEMeasurable (fun ω => Measure.pi (fun _ : Fin m => ν ω)) μ :=
    aemeasurable_measure_pi ν (fun ω => inferInstance) hν_meas
  calc (μ.bind (fun ω => Measure.pi (fun _ : Fin m => ν ω))) (Set.univ.pi C)
      = ∫⁻ ω, (Measure.pi (fun _ : Fin m => ν ω)) (Set.univ.pi C) ∂μ :=
          Measure.bind_apply h_rect_meas h_aemeas
    _ = ∫⁻ ω, (∏ i : Fin m, ν ω (C i)) ∂μ := by
          congr 1; funext ω; exact measure_pi_univ_pi (fun _ => ν ω) C
/-- Source: freer2026_exchangeability_martingale,
“Exchangeability/DeFinetti/ViaMartingale/FiniteProduct.lean: finite_product_formula_id”. -/
lemma finite_product_formula_id
    [StandardBorelSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {α : Type*} [MeasurableSpace α] [StandardBorelSpace α] [Nonempty α]
    (X : ℕ → Ω → α)
    (hX : Contractable μ X)
    (hX_meas : ∀ n, Measurable (X n))
    (ν : Ω → Measure α)
    (hν_prob : ∀ ω, IsProbabilityMeasure (ν ω))
    (hν_meas : ∀ B : Set α, MeasurableSet B → Measurable (fun ω => ν ω B))
    (hν_law : ∀ n B, MeasurableSet B →
        (fun ω => (ν ω B).toReal) =ᵐ[μ] μ[Set.indicator B (fun _ => (1 : ℝ)) ∘ (X n) | tailSigma X])
    (m : ℕ) :
    Measure.map (fun ω => fun i : Fin m => X i ω) μ
      = μ.bind (fun ω => Measure.pi fun _ : Fin m => ν ω) := by
  classical
  let Rectangles : Set (Set (Fin m → α)) :=
    {S | ∃ (C : Fin m → Set α), (∀ i, MeasurableSet (C i)) ∧ S = Set.univ.pi C}
  have Rectangles_def : Rectangles = {S : Set (Fin m → α) | ∃ (B : Fin m → Set α),
      (∀ i, MeasurableSet (B i)) ∧ S = {x | ∀ i, x i ∈ B i}} := by
    ext S; simp only [Rectangles, Set.mem_ofPred_eq]
    constructor <;> (intro ⟨B, hB, hS⟩; refine ⟨B, hB, ?_⟩; rw [hS]; ext x; simp)
  have h_pi : IsPiSystem Rectangles := Rectangles_def ▸ rectangles_isPiSystem (m := m) (α := α)
  have h_gen : (inferInstance : MeasurableSpace (Fin m → α))
      = MeasurableSpace.generateFrom Rectangles :=
    Rectangles_def ▸ rectangles_generate_pi_sigma (m := m) (α := α)
  have h_agree :
    ∀ s ∈ Rectangles,
      (Measure.map (fun ω => fun i : Fin m => X i ω) μ) s
        = (μ.bind (fun ω => Measure.pi fun _ : Fin m => ν ω)) s := by
    rintro s ⟨C, hC, rfl⟩
    have hL :
      (Measure.map (fun ω => fun i : Fin m => X i ω) μ) (Set.univ.pi C)
        = ENNReal.ofReal (∫ ω, indProd X m C ω ∂μ) := by
      have hpre :
        ((fun ω => fun i : Fin m => X i ω) ⁻¹' (Set.univ.pi C))
          = firstRCylinder X m C := by
        ext ω; simp [firstRCylinder]
      have hind := indProd_eq_firstRCylinder_indicator X m C
      have h_meas_eq : μ (firstRCylinder X m C)
          = ENNReal.ofReal (∫ ω, indProd X m C ω ∂μ) := by
        rw [hind]
        rw [← ENNReal.ofReal_toReal (measure_ne_top μ _)]
        congr 1
        have h_int := @integral_indicator_one _ _ μ (firstRCylinder X m C)
          (firstRCylinder_measurable_ambient X m C hX_meas hC)
        simp only [Measure.real] at h_int
        exact h_int.symm
      calc (Measure.map (fun ω => fun i : Fin m => X i ω) μ) (Set.univ.pi C)
          = μ ((fun ω => fun i : Fin m => X i ω) ⁻¹' (Set.univ.pi C)) := by
              refine Measure.map_apply ?_ ?_
              · fun_prop
              · classical
                apply MeasurableSet.univ_pi
                exact hC
        _ = μ (firstRCylinder X m C) := by rw [hpre]
        _ = ENNReal.ofReal (∫ ω, indProd X m C ω ∂μ) := h_meas_eq
    have h_fact : ∀ M ≥ m,
        μ[indProd X m C | futureFiltration X M] =ᵐ[μ]
        (fun ω => ∏ i : Fin m,
          μ[Set.indicator (C i) (fun _ => (1 : ℝ)) ∘ (X 0) | futureFiltration X M] ω) :=
      fun M hMm => finite_level_factorization X hX hX_meas m C hC M hMm
    have h_conv : ∀ i : Fin m,
        (∀ᵐ ω ∂μ, Tendsto (fun M =>
          μ[Set.indicator (C i) (fun _ => (1 : ℝ)) ∘ (X 0) | futureFiltration X M] ω)
          atTop
          (𝓝 (μ[Set.indicator (C i) (fun _ => (1 : ℝ)) ∘ (X 0) | tailSigma X] ω))) := by
      intro i
      have := Exchangeability.Probability.condExp_tendsto_iInf
        (μ := μ) (𝔽 := futureFiltration X)
        (h_filtration := futureFiltration_antitone X)
        (h_le := fun n => futureFiltration_le X n hX_meas)
        (f := (Set.indicator (C i) (fun _ => (1 : ℝ))) ∘ X 0)
        (h_f_int := by
          simpa using
            Exchangeability.Probability.integrable_indicator_comp
              (μ := μ) (X := X 0) (hX := hX_meas 0) (hB := hC i))
      simpa [← tailSigmaFuture_eq_iInf, tailSigmaFuture_eq_tailSigma] using this
    have h_tail : μ[indProd X m C | tailSigma X] =ᵐ[μ]
        (fun ω => ∏ i : Fin m,
          μ[Set.indicator (C i) (fun _ => (1 : ℝ)) ∘ (X 0) | tailSigma X] ω) :=
      tail_factorization_from_future X hX_meas m C hC h_fact h_conv
    have h_int_tail : ∫ ω, indProd X m C ω ∂μ
        = ∫ ω, (∏ i : Fin m,
            μ[Set.indicator (C i) (fun _ => (1 : ℝ)) ∘ (X 0) | tailSigma X] ω) ∂μ :=
      ((integral_congr_ae h_tail.symm).trans (integral_condExp (tailSigma_le X hX_meas))).symm
    have h_swap : (fun ω => ∏ i : Fin m,
          μ[Set.indicator (C i) (fun _ => (1 : ℝ)) ∘ (X 0) | tailSigma X] ω)
        =ᵐ[μ] (fun ω => ∏ i : Fin m, (ν ω (C i)).toReal) := by
      have h_each : ∀ i : Fin m,
          (μ[Set.indicator (C i) (fun _ => (1 : ℝ)) ∘ (X 0) | tailSigma X])
            =ᵐ[μ] (fun ω => (ν ω (C i)).toReal) :=
        fun i => (hν_law 0 (C i) (hC i)).symm
      filter_upwards [ae_all_iff.mpr h_each] with ω hω
      exact Finset.prod_congr rfl (fun i _ => hω i)
    have h_bind :
      (μ.bind (fun ω => Measure.pi fun _ : Fin m => ν ω)) (Set.univ.pi C)
        = ∫⁻ ω, (∏ i : Fin m, ν ω (C i)) ∂μ :=
      bind_apply_univ_pi ν hν_meas C hC
    have h_toReal :
      ∫⁻ ω, (∏ i : Fin m, ν ω (C i)) ∂μ
        = ENNReal.ofReal (∫ ω, (∏ i : Fin m, (ν ω (C i)).toReal) ∂μ) :=
      lintegral_prod_prob_eq_ofReal_integral ν hν_meas C hC
    have hR :
      (μ.bind (fun ω => Measure.pi fun _ : Fin m => ν ω)) (Set.univ.pi C)
        = ENNReal.ofReal (∫ ω, (∏ i : Fin m, (ν ω (C i)).toReal) ∂μ) := by
      rw [h_bind, h_toReal]
    calc (Measure.map (fun ω => fun i : Fin m => X i ω) μ) (Set.univ.pi C)
        = ENNReal.ofReal (∫ ω, indProd X m C ω ∂μ) := hL
      _ = ENNReal.ofReal (∫ ω, (∏ i : Fin m,
            μ[Set.indicator (C i) (fun _ => (1 : ℝ)) ∘ (X 0) | tailSigma X] ω) ∂μ) := by
            rw [h_int_tail]
      _ = ENNReal.ofReal (∫ ω, (∏ i : Fin m, (ν ω (C i)).toReal) ∂μ) := by
            congr 1; exact integral_congr_ae h_swap
      _ = (μ.bind (fun ω => Measure.pi fun _ : Fin m => ν ω)) (Set.univ.pi C) := hR.symm
  have : IsProbabilityMeasure (Measure.map (fun ω => fun i : Fin m => X i ω) μ) :=
    by infer_instance
  have : IsProbabilityMeasure (μ.bind (fun ω => Measure.pi fun _ : Fin m => ν ω)) :=
    MeasureTheory.isProbabilityMeasure_bind
      (aemeasurable_measure_pi ν hν_prob hν_meas)
      (Filter.Eventually.of_forall fun ω => by have := hν_prob ω; infer_instance)
  exact MeasureTheory.ext_of_generate_finite Rectangles h_gen h_pi h_agree (by simp)
/-- Source: freer2026_exchangeability_martingale,
“Exchangeability/DeFinetti/ViaMartingale/FiniteProduct.lean: finite_product_formula_strictMono”. -/
lemma finite_product_formula_strictMono
    [StandardBorelSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {α : Type*} [MeasurableSpace α] [StandardBorelSpace α] [Nonempty α]
    (X : ℕ → Ω → α)
    (hX : Contractable μ X)
    (hX_meas : ∀ n, Measurable (X n))
    (ν : Ω → Measure α)
    (hν_prob : ∀ ω, IsProbabilityMeasure (ν ω))
    (hν_meas : ∀ B : Set α, MeasurableSet B → Measurable (fun ω => ν ω B))
    (hν_law : ∀ n B, MeasurableSet B →
        (fun ω => (ν ω B).toReal) =ᵐ[μ] μ[Set.indicator B (fun _ => (1 : ℝ)) ∘ (X n) | tailSigma X])
    (m : ℕ) (k : Fin m → ℕ) (hk : StrictMono k) :
    Measure.map (fun ω => fun i : Fin m => X (k i) ω) μ
      = μ.bind (fun ω => Measure.pi fun _ : Fin m => ν ω) := by
  classical
  calc
    Measure.map (fun ω => fun i : Fin m => X (k i) ω) μ
        = Measure.map (fun ω => fun i : Fin m => X i ω) μ := by simpa using hX m k hk
    _   = μ.bind (fun ω => Measure.pi fun _ : Fin m => ν ω) :=
          finite_product_formula_id X hX hX_meas ν hν_prob hν_meas hν_law m
/-- Source: freer2026_exchangeability_martingale,
“Exchangeability/DeFinetti/ViaMartingale/FiniteProduct.lean: finite_product_formula”. -/
lemma finite_product_formula
    [StandardBorelSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {α : Type*} [MeasurableSpace α] [StandardBorelSpace α] [Nonempty α]
    (X : ℕ → Ω → α)
    (hX : Contractable μ X)
    (hX_meas : ∀ n, Measurable (X n))
    (ν : Ω → Measure α)
    (hν_prob : ∀ ω, IsProbabilityMeasure (ν ω))
    (hν_meas : ∀ B : Set α, MeasurableSet B → Measurable (fun ω => ν ω B))
    (hν_law : ∀ n B, MeasurableSet B →
        (fun ω => (ν ω B).toReal) =ᵐ[μ] μ[Set.indicator B (fun _ => (1 : ℝ)) ∘ (X n) | tailSigma X])
    (m : ℕ) (k : Fin m → ℕ) (hk : StrictMono k) :
  Measure.map (fun ω => fun i : Fin m => X (k i) ω) μ
    = μ.bind (fun ω => Measure.pi fun _ : Fin m => ν ω) :=
  finite_product_formula_strictMono X hX hX_meas ν hν_prob hν_meas hν_law m k hk
end Exchangeability.DeFinetti.ViaMartingale
end
end Rhone.Coalescent.External
