/-
Copyright (c) 2025 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
/-
Provenance:
  source: https://github.com/cameronfreer/exchangeability
  commit: e0532e59ceff23edab44dda9ab0655debbc9cc22
  path: Exchangeability/DeFinetti/ViaMartingale/KallenbergChain.lean
  license: Apache-2.0
  authors: Cameron Freer
  bib: freer2026_exchangeability_martingale
  declarations: Rhone.Coalescent.External.Exchangeability.DeFinetti.ViaMartingale.pair_law_shift_eq_of_contractable <- Exchangeability.DeFinetti.ViaMartingale.pair_law_shift_eq_of_contractable, [https://github.com/cameronfreer/exchangeability/blob/e0532e59ceff23edab44dda9ab0655debbc9cc22/Exchangeability/DeFinetti/ViaMartingale/KallenbergChain.lean]
    Rhone.Coalescent.External.Exchangeability.DeFinetti.ViaMartingale.condExp_indicator_revFiltration_eq_tail <- Exchangeability.DeFinetti.ViaMartingale.condExp_indicator_revFiltration_eq_tail, [https://github.com/cameronfreer/exchangeability/blob/e0532e59ceff23edab44dda9ab0655debbc9cc22/Exchangeability/DeFinetti/ViaMartingale/KallenbergChain.lean]
    Rhone.Coalescent.External.Exchangeability.DeFinetti.ViaMartingale.projectPairSeq_measurable <- Exchangeability.DeFinetti.ViaMartingale.projectPairSeq_measurable, [https://github.com/cameronfreer/exchangeability/blob/e0532e59ceff23edab44dda9ab0655debbc9cc22/Exchangeability/DeFinetti/ViaMartingale/KallenbergChain.lean]
    Rhone.Coalescent.External.Exchangeability.DeFinetti.ViaMartingale.pairInjection_strictMono <- Exchangeability.DeFinetti.ViaMartingale.pairInjection_strictMono, [https://github.com/cameronfreer/exchangeability/blob/e0532e59ceff23edab44dda9ab0655debbc9cc22/Exchangeability/DeFinetti/ViaMartingale/KallenbergChain.lean]
    Rhone.Coalescent.External.Exchangeability.DeFinetti.ViaMartingale.condExp_indicator_revFiltration_eq_of_le <- Exchangeability.DeFinetti.ViaMartingale.condExp_indicator_revFiltration_eq_of_le, [https://github.com/cameronfreer/exchangeability/blob/e0532e59ceff23edab44dda9ab0655debbc9cc22/Exchangeability/DeFinetti/ViaMartingale/KallenbergChain.lean]
    Rhone.Coalescent.External.Exchangeability.DeFinetti.ViaMartingale.pairInjection <- Exchangeability.DeFinetti.ViaMartingale.pairInjection, [https://github.com/cameronfreer/exchangeability/blob/e0532e59ceff23edab44dda9ab0655debbc9cc22/Exchangeability/DeFinetti/ViaMartingale/KallenbergChain.lean]
    Rhone.Coalescent.External.Exchangeability.DeFinetti.ViaMartingale.projectPairSeq <- Exchangeability.DeFinetti.ViaMartingale.projectPairSeq [https://github.com/cameronfreer/exchangeability/blob/e0532e59ceff23edab44dda9ab0655debbc9cc22/Exchangeability/DeFinetti/ViaMartingale/KallenbergChain.lean]
  changes: Ported from Lean v4.30.0 to v4.35.0-rc3; wrapped declarations in
    Rhone.Coalescent.External; updated Mathlib proof APIs without changing statements;
    converted to public modules; shortened comments.
Source: freer2026_exchangeability_martingale,
“Exchangeability/DeFinetti/ViaMartingale/KallenbergChain.lean”.
-/
module
public import Rhone.External.Exchangeability.Contractability
public import Rhone.External.Exchangeability.Core
public import Rhone.External.Exchangeability.DeFinetti.ViaMartingale.RevFiltration
public import Rhone.External.Exchangeability.DeFinetti.ViaMartingale.ShiftOperations
public import Rhone.External.Exchangeability.Probability.TripleLawDropInfo.DropInfo
public import Rhone.External.Exchangeability.Probability.Martingale.Convergence
/-! # Imported exchangeability: DeFinetti / ViaMartingale / KallenbergChain -/
@[expose] public section
namespace Rhone.Coalescent.External
open _root_.MeasureTheory MeasurableSpace _root_.Filter
open scoped ENNReal Topology
namespace Exchangeability.DeFinetti.ViaMartingale
variable {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
def projectPairSeq : (ℕ → α) → α × (ℕ → α) :=
  fun f => (f 0, fun n => f (n + 1))
/-- Source: freer2026_exchangeability_martingale,
“Exchangeability/DeFinetti/ViaMartingale/KallenbergChain.lean: projectPairSeq_measurable”. -/
@[fun_prop]
lemma projectPairSeq_measurable : Measurable (projectPairSeq : (ℕ → α) → α × (ℕ → α)) :=
  by
    refine Measurable.prod (measurable_pi_apply (0 : ℕ)) ?_
    fun_prop
def pairInjection (k m : ℕ) : ℕ → ℕ
  | 0 => k
  | n + 1 => m + n
omit [MeasurableSpace Ω] [MeasurableSpace α] in
/-- Source: freer2026_exchangeability_martingale,
“Exchangeability/DeFinetti/ViaMartingale/KallenbergChain.lean: pairInjection_strictMono”. -/
lemma pairInjection_strictMono (k m : ℕ) (hk : k < m) : StrictMono (pairInjection k m) := by
  intro i j hij
  match i, j with
  | 0, 0 => exact (Nat.lt_irrefl 0 hij).elim
  | 0, _ + 1 | _ + 1, _ + 1 => simp only [pairInjection]; omega
  | _ + 1, 0 => exact (Nat.not_lt_zero _ hij).elim
/-- Source: freer2026_exchangeability_martingale,
“Exchangeability/DeFinetti/ViaMartingale/KallenbergChain.lean: pair_law_shift_eq_of_contractable”.
-/
lemma pair_law_shift_eq_of_contractable
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → α} (hContr : Contractable μ X) (hX : ∀ n, Measurable (X n))
    {k m n : ℕ} (hkm : k < m) (hmn : m ≤ n) :
    Measure.map (fun ω => (X k ω, shiftRV X m ω)) μ =
    Measure.map (fun ω => (X k ω, shiftRV X n ω)) μ := by
  have hkn : k < n := Nat.lt_of_lt_of_le hkm hmn
  let seqM : Ω → ℕ → α := fun ω i => X (pairInjection k m i) ω
  let seqN : Ω → ℕ → α := fun ω i => X (pairInjection k n i) ω
  have hSeqM_meas : Measurable seqM := by
    fun_prop
  have hSeqN_meas : Measurable seqN := by
    fun_prop
  have h_seq_eq : Measure.map seqM μ = Measure.map seqN μ := by
    have : IsProbabilityMeasure (Measure.map seqM μ) :=
      by infer_instance
    have : IsProbabilityMeasure (Measure.map seqN μ) :=
      by infer_instance
    apply Exchangeability.measure_eq_of_fin_marginals_eq_prob
    intro r S _hS
    rw [Measure.map_map (measurable_prefixProj (α := α)) hSeqM_meas,
        Measure.map_map (measurable_prefixProj (α := α)) hSeqN_meas]
    have hcompM : (prefixProj (α := α) r) ∘ seqM =
        fun ω (i : Fin r) => X (pairInjection k m i) ω := rfl
    have hcompN : (prefixProj (α := α) r) ∘ seqN =
        fun ω (i : Fin r) => X (pairInjection k n i) ω := rfl
    rw [hcompM, hcompN]
    exact congrArg (· S) (hContr.allStrictMono_eq r
      (fun i => pairInjection k m i.val) (fun i => pairInjection k n i.val)
      (fun _ _ hij => pairInjection_strictMono k m hkm hij)
      (fun _ _ hij => pairInjection_strictMono k n hkn hij))
  have h_factor : ∀ j, (fun ω => (X k ω, shiftRV X j ω)) =
      projectPairSeq ∘ fun ω i => X (pairInjection k j i) ω :=
    fun _ => funext fun ω => by
      simp only [projectPairSeq, pairInjection, Function.comp_apply, Prod.mk.injEq]
      trivial
  rw [h_factor m, h_factor n,
      ← Measure.map_map projectPairSeq_measurable hSeqM_meas,
      ← Measure.map_map projectPairSeq_measurable hSeqN_meas, h_seq_eq]
/-- Source: freer2026_exchangeability_martingale,
“Exchangeability/DeFinetti/ViaMartingale/KallenbergChain.lean:
condExp_indicator_revFiltration_eq_of_le”. -/
lemma condExp_indicator_revFiltration_eq_of_le
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → α} (hContr : Contractable μ X) (hX : ∀ n, Measurable (X n))
    {k m n : ℕ} (hkm : k < m) (hmn : m ≤ n)
    {B : Set α} (hB : MeasurableSet B) :
    μ[Set.indicator (X k ⁻¹' B) (fun _ => (1 : ℝ)) | revFiltration X m]
      =ᵐ[μ]
    μ[Set.indicator (X k ⁻¹' B) (fun _ => (1 : ℝ)) | revFiltration X n] :=
  condExp_indicator_eq_of_law_eq_of_comap_le (X k) (shiftRV X n) (shiftRV X m)
    (hX k) (measurable_shiftRV hX) (measurable_shiftRV hX)
    (pair_law_shift_eq_of_contractable hContr hX hkm hmn).symm
    (revFiltration_antitone X hmn) hB
/-- Source: freer2026_exchangeability_martingale,
“Exchangeability/DeFinetti/ViaMartingale/KallenbergChain.lean:
condExp_indicator_revFiltration_eq_tail”. -/
lemma condExp_indicator_revFiltration_eq_tail
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → α} (hContr : Contractable μ X) (hX : ∀ n, Measurable (X n))
    {k m : ℕ} (hkm : k < m)
    {B : Set α} (hB : MeasurableSet B) :
    μ[Set.indicator (X k ⁻¹' B) (fun _ => (1 : ℝ)) | revFiltration X m]
      =ᵐ[μ]
    μ[Set.indicator (X k ⁻¹' B) (fun _ => (1 : ℝ)) | tailSigma X] := by
  set φ : Ω → ℝ := Set.indicator (X k ⁻¹' B) (fun _ => (1 : ℝ))
  set f := fun n => μ[φ | revFiltration X n]
  have hφ_int : Integrable φ μ := .indicator (integrable_const 1) ((hX k) hB)
  have h_conv := Exchangeability.Probability.condExp_tendsto_iInf
    (revFiltration_antitone X) (revFiltration_le X hX) φ hφ_int
  have h_const : ∀ n, m ≤ n → f n =ᵐ[μ] f m :=
    fun n hn => (condExp_indicator_revFiltration_eq_of_le hContr hX hkm hn hB).symm
  have h_ae_const : ∀ᵐ ω ∂μ, ∀ n ≥ m, f n ω = f m ω := by
    rw [ae_all_iff]; intro n
    by_cases hn : m ≤ n
    · filter_upwards [h_const n hn] with ω hω _ using hω
    · filter_upwards with _ hmn using (hn hmn).elim
  filter_upwards [h_conv, h_ae_const] with ω h_tendsto h_all_const
  exact tendsto_const_nhds_iff.mp <|
    h_tendsto.congr' (eventually_atTop.mpr ⟨m, fun n hn => h_all_const n hn⟩)
end Exchangeability.DeFinetti.ViaMartingale
end Rhone.Coalescent.External
