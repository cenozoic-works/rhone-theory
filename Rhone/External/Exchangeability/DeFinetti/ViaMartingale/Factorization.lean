/-
Copyright (c) 2025 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
/-
Provenance:
  source: https://github.com/cameronfreer/exchangeability
  commit: e0532e59ceff23edab44dda9ab0655debbc9cc22
  path: Exchangeability/DeFinetti/ViaMartingale/Factorization.lean
  license: Apache-2.0
  authors: Cameron Freer
  bib: freer2026_exchangeability_martingale
  declarations: Rhone.Coalescent.External.Exchangeability.DeFinetti.ViaMartingale.block_coord_condIndep <- Exchangeability.DeFinetti.ViaMartingale.block_coord_condIndep, [https://github.com/cameronfreer/exchangeability/blob/e0532e59ceff23edab44dda9ab0655debbc9cc22/Exchangeability/DeFinetti/ViaMartingale/Factorization.lean]
    Rhone.Coalescent.External.Exchangeability.DeFinetti.ViaMartingale.condexp_indicator_inter_of_condIndep <- Exchangeability.DeFinetti.ViaMartingale.condexp_indicator_inter_of_condIndep, [https://github.com/cameronfreer/exchangeability/blob/e0532e59ceff23edab44dda9ab0655debbc9cc22/Exchangeability/DeFinetti/ViaMartingale/Factorization.lean]
    Rhone.Coalescent.External.Exchangeability.DeFinetti.ViaMartingale.finite_level_factorization <- Exchangeability.DeFinetti.ViaMartingale.finite_level_factorization, [https://github.com/cameronfreer/exchangeability/blob/e0532e59ceff23edab44dda9ab0655debbc9cc22/Exchangeability/DeFinetti/ViaMartingale/Factorization.lean]
    Rhone.Coalescent.External.Exchangeability.DeFinetti.ViaMartingale.tail_factorization_from_future <- Exchangeability.DeFinetti.ViaMartingale.tail_factorization_from_future [https://github.com/cameronfreer/exchangeability/blob/e0532e59ceff23edab44dda9ab0655debbc9cc22/Exchangeability/DeFinetti/ViaMartingale/Factorization.lean]
  changes: Ported from Lean v4.30.0 to v4.35.0-rc3; wrapped declarations in
    Rhone.Coalescent.External; updated Mathlib proof APIs without changing statements;
    converted to public modules; shortened comments.
Source: freer2026_exchangeability_martingale,
“Exchangeability/DeFinetti/ViaMartingale/Factorization.lean”.
-/
module
public import Mathlib.Probability.ConditionalExpectation
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Rhone.External.Exchangeability.Contractability
public import Rhone.External.Exchangeability.Probability.CondExp
public import Rhone.External.Exchangeability.Probability.CondIndep
public import Rhone.External.Exchangeability.Probability.Martingale
public import Rhone.External.Exchangeability.DeFinetti.ViaMartingale.ShiftOperations
public import Rhone.External.Exchangeability.DeFinetti.ViaMartingale.FutureFiltration
public import Rhone.External.Exchangeability.DeFinetti.ViaMartingale.CondExpConvergence
public import Rhone.External.Exchangeability.DeFinetti.ViaMartingale.IndicatorAlgebra
public import Rhone.External.Exchangeability.DeFinetti.ViaMartingale.PairLawEquality
public import Rhone.External.Exchangeability.DeFinetti.MartingaleHelpers
public import Rhone.External.Exchangeability.PathSpace.CylinderHelpers
/-! # Imported exchangeability: DeFinetti / ViaMartingale / Factorization -/
@[expose] public section
namespace Rhone.Coalescent.External
noncomputable section
open scoped MeasureTheory Topology
open _root_.MeasureTheory _root_.ProbabilityTheory _root_.Filter
open Exchangeability.PathSpace Exchangeability.DeFinetti.MartingaleHelpers
namespace Exchangeability.DeFinetti.ViaMartingale
variable {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
/-- Source: freer2026_exchangeability_martingale,
“Exchangeability/DeFinetti/ViaMartingale/Factorization.lean: block_coord_condIndep”. -/
lemma block_coord_condIndep
    {Ω α : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [MeasurableSpace α] [StandardBorelSpace α]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (X : ℕ → Ω → α)
    (hX : Contractable μ X)
    (hX_meas : ∀ n, Measurable (X n))
    {r m : ℕ} (hrm : r < m) :
  ProbabilityTheory.CondIndep
    (futureFiltration X m)
    (firstRSigma X r)
    (MeasurableSpace.comap (X r) inferInstance)
    (futureFiltration_le X m hX_meas)
    μ := by
  apply Exchangeability.Probability.condIndep_of_indicator_condexp_eq
  · exact firstRSigma_le_ambient X r hX_meas
  · intro s hs; rcases hs with ⟨t, ht, rfl⟩; exact (hX_meas r) ht
  rintro H ⟨B, hB, rfl⟩
  exact condExp_Xr_indicator_eq_of_contractable hX hX_meas (Nat.le_of_lt hrm) hB
/-- Source: freer2026_exchangeability_martingale,
“Exchangeability/DeFinetti/ViaMartingale/Factorization.lean: condexp_indicator_inter_of_condIndep”.
-/
lemma condexp_indicator_inter_of_condIndep
    {Ω : Type*} {m₀ : MeasurableSpace Ω} [StandardBorelSpace Ω]
    {μ : @Measure Ω m₀} [IsProbabilityMeasure μ]
    {m mF mH : MeasurableSpace Ω}
    (hm : m ≤ m₀) (hmF : mF ≤ m₀) (hmH : mH ≤ m₀)
    (hCI : ProbabilityTheory.CondIndep m mF mH hm μ)
    {A B : Set Ω} (hA : MeasurableSet[mF] A) (hB : MeasurableSet[mH] B) :
    μ[(A ∩ B).indicator (fun _ => (1 : ℝ)) | m]
      =ᵐ[μ]
    (μ[A.indicator (fun _ => (1 : ℝ)) | m] *
     μ[B.indicator (fun _ => (1 : ℝ)) | m]) :=
  Exchangeability.Probability.condexp_indicator_inter_bridge hm hmF hmH hCI hA hB
/-- Source: freer2026_exchangeability_martingale,
“Exchangeability/DeFinetti/ViaMartingale/Factorization.lean: finite_level_factorization”. -/
lemma finite_level_factorization
    {Ω α : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [MeasurableSpace α] [StandardBorelSpace α]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (X : ℕ → Ω → α)
    (hX : Contractable μ X)
    (hX_meas : ∀ n, Measurable (X n))
    (r : ℕ) (C : Fin r → Set α) (hC : ∀ i, MeasurableSet (C i))
    (m : ℕ) (hm : m ≥ r) :
    μ[indProd X r C | futureFiltration X m]
      =ᵐ[μ]
    (fun ω => ∏ i : Fin r,
      μ[Set.indicator (C i) (fun _ => (1 : ℝ)) ∘ (X 0) | futureFiltration X m] ω) := by
  classical
  induction r with
  | zero =>
    have h_ind : indProd X 0 C = fun _ => 1 := funext fun _ => by simp [indProd]
    have h_rhs : (fun ω => ∏ i : Fin 0,
        μ[Set.indicator (C i) (fun _ => (1 : ℝ)) ∘ (X 0) | futureFiltration X m] ω) = fun _ => 1 :=
      funext fun _ => by simp
    conv_lhs => rw [h_ind]
    rw [condExp_const (futureFiltration_le X m hX_meas), h_rhs]
  | succ r ih =>
    have hrm : r < m := Nat.lt_of_succ_le hm
    let Cinit : Fin r → Set α := fun j => C (Fin.castSucc j)
    let Clast : Set α := C ⟨r, Nat.lt_succ_self r⟩
    have hCinit : ∀ j, MeasurableSet (Cinit j) := fun j => hC _
    have hClast : MeasurableSet Clast := hC ⟨r, Nat.lt_succ_self r⟩
    have hsplit : indProd X (r+1) C
        = fun ω => indProd X r Cinit ω * Set.indicator Clast (fun _ => (1 : ℝ)) (X r ω) := by
      funext ω
      simp only [indProd, Cinit, Clast]
      rw [Fin.prod_univ_castSucc]; rfl
    set A := firstRCylinder X r Cinit with hA_def
    set B := X r ⁻¹' Clast with hB_def
    have hf_indicator : indProd X r Cinit = A.indicator (fun _ => (1 : ℝ)) :=
      indProd_eq_firstRCylinder_indicator X r Cinit
    have hg_indicator : (Set.indicator Clast (fun _ => (1 : ℝ)) ∘ X r)
        = B.indicator (fun _ => (1 : ℝ)) :=
      indicator_comp_preimage (X r) Clast 1
    have hprod_indicator :
        (fun ω => indProd X r Cinit ω * (Set.indicator Clast (fun _ => (1 : ℝ)) (X r ω)))
        = (A ∩ B).indicator (fun _ => (1 : ℝ)) := by
      ext ω
      have hg' : Set.indicator Clast (fun _ => (1 : ℝ)) (X r ω) =
          B.indicator (fun _ => (1 : ℝ)) ω := by
        simpa only [Function.comp_apply] using congr_fun hg_indicator ω
      rw [congr_fun hf_indicator ω, hg']
      have := congr_fun (indicator_mul_indicator_eq_indicator_inter A B 1 1) ω
      simp only [Pi.mul_apply] at this
      convert this using 1
      ring_nf
    have hA_meas_firstR : MeasurableSet[firstRSigma X r] A := by
      rw [hA_def]
      exact firstRCylinder_measurable_in_firstRSigma X r Cinit hCinit
    have hB_meas_Xr : MeasurableSet[MeasurableSpace.comap (X r) inferInstance] B := by
      rw [hB_def]
      exact ⟨Clast, hClast, rfl⟩
    have h_condIndep : ProbabilityTheory.CondIndep
        (futureFiltration X m)
        (firstRSigma X r)
        (MeasurableSpace.comap (X r) inferInstance)
        (futureFiltration_le X m hX_meas)
        μ :=
      block_coord_condIndep X hX hX_meas hrm
    have hfactor :
        μ[(A.indicator (fun _ => (1 : ℝ))) * (B.indicator (fun _ => (1 : ℝ)))
          | futureFiltration X m]
          =ᵐ[μ]
        (fun ω => (μ[A.indicator (fun _ => (1 : ℝ)) | futureFiltration X m] ω)
                  * (μ[B.indicator (fun _ => (1 : ℝ)) | futureFiltration X m] ω)) := by
      have h_inter : (A.indicator (fun _ => (1 : ℝ))) * (B.indicator (fun _ => (1 : ℝ)))
                   = (A ∩ B).indicator (fun _ => (1 : ℝ)) := by
        ext ω; simp only [Pi.mul_apply]
        simpa using congr_fun (indicator_mul_indicator_eq_indicator_inter A B 1 1) ω
      calc μ[(A.indicator (fun _ => (1 : ℝ))) * (B.indicator (fun _ => (1 : ℝ)))
          | futureFiltration X m]
          _ =ᵐ[μ] μ[(A ∩ B).indicator (fun _ => (1 : ℝ)) | futureFiltration X m] :=
            condExp_congr_ae (EventuallyEq.of_eq h_inter)
          _ =ᵐ[μ] (μ[A.indicator (fun _ => (1 : ℝ)) | futureFiltration X m] *
                   μ[B.indicator (fun _ => (1 : ℝ)) | futureFiltration X m]) :=
            condexp_indicator_inter_of_condIndep
              (futureFiltration_le X m hX_meas)
              (firstRSigma_le_ambient X r hX_meas)
              (fun s hs => by obtain ⟨t, ht, rfl⟩ := hs; exact (hX_meas r) ht)
              h_condIndep
              hA_meas_firstR
              hB_meas_Xr
    have hIH : μ[indProd X r Cinit | futureFiltration X m] =ᵐ[μ]
        (fun ω => ∏ i : Fin r,
          μ[Set.indicator (Cinit i) (fun _ => (1 : ℝ)) ∘ (X 0) | futureFiltration X m] ω) :=
      ih Cinit hCinit (Nat.le_of_succ_le hm)
    have hswap : μ[(Set.indicator Clast (fun _ => (1 : ℝ)) ∘ X r) | futureFiltration X m]
        =ᵐ[μ]
        μ[(Set.indicator Clast (fun _ => (1 : ℝ)) ∘ X 0) | futureFiltration X m] := by
      have h1 := condexp_convergence hX hX_meas r m (Nat.le_of_lt hrm) Clast hClast
      have h2 := condexp_convergence hX hX_meas 0 m (Nat.zero_le m) Clast hClast
      exact h1.symm.trans h2
    calc μ[indProd X (r+1) C | futureFiltration X m]
        _ =ᵐ[μ] μ[(fun ω => indProd X r Cinit ω
                      * Set.indicator Clast (fun _ => (1 : ℝ)) (X r ω))
                   | futureFiltration X m] := by
          refine condExp_congr_ae (EventuallyEq.of_eq hsplit)
        _ =ᵐ[μ] μ[(A.indicator (fun _ => (1 : ℝ)))
                   * (B.indicator (fun _ => (1 : ℝ)))
                   | futureFiltration X m] := by
          refine condExp_congr_ae (EventuallyEq.of_eq ?_)
          funext ω
          rw [← hf_indicator, ← hg_indicator]; rfl
        _ =ᵐ[μ] (fun ω => (μ[A.indicator (fun _ => (1 : ℝ)) | futureFiltration X m] ω)
                          * (μ[B.indicator (fun _ => (1 : ℝ)) | futureFiltration X m] ω)) := hfactor
        _ =ᵐ[μ] (fun ω => (μ[indProd X r Cinit | futureFiltration X m] ω)
                          * (μ[Set.indicator Clast (fun _ => (1 : ℝ)) ∘ X r
                              | futureFiltration X m] ω)) :=
          (condExp_congr_ae (.of_eq hf_indicator.symm)).mul
            (condExp_congr_ae (.of_eq hg_indicator.symm))
        _ =ᵐ[μ] (fun ω => (∏ i : Fin r,
                            μ[Set.indicator (Cinit i) (fun _ => (1 : ℝ)) ∘ (X 0)
                              | futureFiltration X m] ω)
                          * (μ[Set.indicator Clast (fun _ => (1 : ℝ)) ∘ X r
                              | futureFiltration X m] ω)) :=
          hIH.mul .rfl
        _ =ᵐ[μ] (fun ω => (∏ i : Fin r,
                            μ[Set.indicator (Cinit i) (fun _ => (1 : ℝ)) ∘ (X 0)
                              | futureFiltration X m] ω)
                          * μ[Set.indicator Clast (fun _ => (1 : ℝ)) ∘ (X 0)
                              | futureFiltration X m] ω) :=
          EventuallyEq.rfl.mul hswap
        _ =ᵐ[μ] (fun ω => ∏ i : Fin (r+1),
                            μ[Set.indicator (C i) (fun _ => (1 : ℝ)) ∘ (X 0)
                              | futureFiltration X m] ω) := by
          apply EventuallyEq.of_eq
          funext ω
          symm
          rw [Fin.prod_univ_castSucc]
          simp only [Cinit, Clast, Fin.last]
/-- Source: freer2026_exchangeability_martingale,
“Exchangeability/DeFinetti/ViaMartingale/Factorization.lean: tail_factorization_from_future”. -/
lemma tail_factorization_from_future
    {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (X : ℕ → Ω → α)
    (hX : ∀ n, Measurable (X n))
    (r : ℕ) (C : Fin r → Set α) (hC : ∀ i, MeasurableSet (C i))
    (h_fact :
      ∀ m ≥ r,
        μ[indProd X r C | futureFiltration X m]
          =ᵐ[μ]
        (fun ω => ∏ i : Fin r,
          μ[Set.indicator (C i) (fun _ => (1 : ℝ)) ∘ (X 0) | futureFiltration X m] ω))
    (h_rev :
      ∀ i : Fin r,
        (∀ᵐ ω ∂μ,
          Tendsto (fun m => μ[Set.indicator (C i) (fun _ => (1 : ℝ)) ∘ (X 0)
                                 | futureFiltration X m] ω)
                  atTop
                  (𝓝 (μ[Set.indicator (C i) (fun _ => (1 : ℝ)) ∘ (X 0)
                          | tailSigma X] ω)))) :
    μ[indProd X r C | tailSigma X]
      =ᵐ[μ]
    (fun ω => ∏ i : Fin r,
        μ[Set.indicator (C i) (fun _ => (1 : ℝ)) ∘ (X 0) | tailSigma X] ω) := by
  classical
  have h_lhs_conv : ∀ᵐ ω ∂μ,
      Tendsto (fun m => μ[indProd X r C | futureFiltration X m] ω)
              atTop
              (𝓝 (μ[indProd X r C | tailSigma X] ω)) := by
    have h_conv := Exchangeability.Probability.condExp_tendsto_iInf
      (μ := μ)
      (𝔽 := futureFiltration X)
      (h_filtration := futureFiltration_antitone X)
      (h_le := fun n => futureFiltration_le X n hX)
      (f := indProd X r C)
      (h_f_int := indProd_integrable X r C hX hC)
    simpa only [← tailSigmaFuture_eq_iInf, tailSigmaFuture_eq_tailSigma] using h_conv
  have h_rhs_conv : ∀ᵐ ω ∂μ,
      Tendsto (fun m => ∏ i : Fin r,
                  μ[Set.indicator (C i) (fun _ => (1 : ℝ)) ∘ (X 0) | futureFiltration X m] ω)
              atTop
              (𝓝 (∏ i : Fin r,
                  μ[Set.indicator (C i) (fun _ => (1 : ℝ)) ∘ (X 0) | tailSigma X] ω)) := by
    filter_upwards [ae_all_iff.mpr h_rev] with ω hω
    exact tendsto_finsetProd _ (fun i _ => hω i)
  have h_eq_ae : ∀ᵐ ω ∂μ,
      μ[indProd X r C | tailSigma X] ω
        = (∏ i : Fin r,
            μ[Set.indicator (C i) (fun _ => (1 : ℝ)) ∘ (X 0) | tailSigma X] ω) := by
    have h_fact_large : ∀ᵐ ω ∂μ, ∀ m ≥ r,
        μ[indProd X r C | futureFiltration X m] ω
          = (∏ i : Fin r,
              μ[Set.indicator (C i) (fun _ => (1 : ℝ)) ∘ (X 0) | futureFiltration X m] ω) := by
      have h_count_inter : ∀ᵐ ω ∂μ, ∀ m : {m // m ≥ r},
          μ[indProd X r C | futureFiltration X m] ω
            = (∏ i : Fin r,
                μ[Set.indicator (C i) (fun _ => (1 : ℝ)) ∘ (X 0) | futureFiltration X m] ω) := by
        rw [ae_all_iff]
        intro ⟨m, hm⟩
        exact h_fact m hm
      filter_upwards [h_count_inter] with ω hω m hm
      exact hω ⟨m, hm⟩
    filter_upwards [h_lhs_conv, h_rhs_conv, h_fact_large] with ω hlhs hrhs hfact
    exact tendsto_nhds_unique hlhs
      (hrhs.congr' (eventually_atTop.mpr ⟨r, fun m hm => (hfact m hm).symm⟩))
  exact h_eq_ae
end Exchangeability.DeFinetti.ViaMartingale
end
end Rhone.Coalescent.External
