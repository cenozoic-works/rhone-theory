/-
Copyright (c) 2025 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
/-
Provenance:
  source: https://github.com/cameronfreer/exchangeability
  commit: e0532e59ceff23edab44dda9ab0655debbc9cc22
  path: Exchangeability/DeFinetti/ViaMartingale/PairLawEquality.lean
  license: Apache-2.0
  authors: Cameron Freer
  bib: freer2026_exchangeability_martingale
  declarations: Rhone.Coalescent.External.Exchangeability.DeFinetti.ViaMartingale.phi1 <- Exchangeability.DeFinetti.ViaMartingale.phi1, [https://github.com/cameronfreer/exchangeability/blob/e0532e59ceff23edab44dda9ab0655debbc9cc22/Exchangeability/DeFinetti/ViaMartingale/PairLawEquality.lean]
    Rhone.Coalescent.External.Exchangeability.DeFinetti.ViaMartingale.phi0 <- Exchangeability.DeFinetti.ViaMartingale.phi0, [https://github.com/cameronfreer/exchangeability/blob/e0532e59ceff23edab44dda9ab0655debbc9cc22/Exchangeability/DeFinetti/ViaMartingale/PairLawEquality.lean]
    Rhone.Coalescent.External.Exchangeability.DeFinetti.ViaMartingale.condExp_Xr_indicator_eq_of_contractable <- Exchangeability.DeFinetti.ViaMartingale.condExp_Xr_indicator_eq_of_contractable, [https://github.com/cameronfreer/exchangeability/blob/e0532e59ceff23edab44dda9ab0655debbc9cc22/Exchangeability/DeFinetti/ViaMartingale/PairLawEquality.lean]
    Rhone.Coalescent.External.Exchangeability.DeFinetti.ViaMartingale.condExp_indicator_eq_of_contractable <- Exchangeability.DeFinetti.ViaMartingale.condExp_indicator_eq_of_contractable, [https://github.com/cameronfreer/exchangeability/blob/e0532e59ceff23edab44dda9ab0655debbc9cc22/Exchangeability/DeFinetti/ViaMartingale/PairLawEquality.lean]
    Rhone.Coalescent.External.Exchangeability.DeFinetti.ViaMartingale.phi1_strictMono <- Exchangeability.DeFinetti.ViaMartingale.phi1_strictMono, [https://github.com/cameronfreer/exchangeability/blob/e0532e59ceff23edab44dda9ab0655debbc9cc22/Exchangeability/DeFinetti/ViaMartingale/PairLawEquality.lean]
    Rhone.Coalescent.External.Exchangeability.DeFinetti.ViaMartingale.pair_law_eq_of_contractable <- Exchangeability.DeFinetti.ViaMartingale.pair_law_eq_of_contractable, [https://github.com/cameronfreer/exchangeability/blob/e0532e59ceff23edab44dda9ab0655debbc9cc22/Exchangeability/DeFinetti/ViaMartingale/PairLawEquality.lean]
    Rhone.Coalescent.External.Exchangeability.DeFinetti.ViaMartingale.comap_consRV_eq_sup <- Exchangeability.DeFinetti.ViaMartingale.comap_consRV_eq_sup, [https://github.com/cameronfreer/exchangeability/blob/e0532e59ceff23edab44dda9ab0655debbc9cc22/Exchangeability/DeFinetti/ViaMartingale/PairLawEquality.lean]
    Rhone.Coalescent.External.Exchangeability.DeFinetti.ViaMartingale.phi0_strictMono <- Exchangeability.DeFinetti.ViaMartingale.phi0_strictMono [https://github.com/cameronfreer/exchangeability/blob/e0532e59ceff23edab44dda9ab0655debbc9cc22/Exchangeability/DeFinetti/ViaMartingale/PairLawEquality.lean]
  changes: Ported from Lean v4.30.0 to v4.35.0-rc3; wrapped declarations in
    Rhone.Coalescent.External; updated Mathlib proof APIs without changing statements;
    converted to public modules; shortened comments.
Source: freer2026_exchangeability_martingale,
“Exchangeability/DeFinetti/ViaMartingale/PairLawEquality.lean”.
-/
module
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Rhone.External.Exchangeability.Core
public import Rhone.External.Exchangeability.Contractability
public import Rhone.External.Exchangeability.Probability.CondExp
public import Rhone.External.Exchangeability.Probability.CondIndep
public import Rhone.External.Exchangeability.Probability.TripleLawDropInfo
public import Rhone.External.Exchangeability.DeFinetti.MartingaleHelpers
public import Rhone.External.Exchangeability.DeFinetti.ViaMartingale.ShiftOperations
public import Rhone.External.Exchangeability.DeFinetti.ViaMartingale.LocalInfrastructure
/-! # Imported exchangeability: DeFinetti / ViaMartingale / PairLawEquality -/
@[expose] public section
namespace Rhone.Coalescent.External
noncomputable section
open scoped MeasureTheory
open _root_.MeasureTheory _root_.Filter
namespace Exchangeability.DeFinetti.ViaMartingale
variable {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
variable {μ : Measure Ω}
def phi0 (r m : ℕ) : ℕ → ℕ := fun n =>
  if n < r then n else n + (m - r + 1)
def phi1 (r m : ℕ) : ℕ → ℕ := fun n =>
  if n ≤ r then n else n + (m - r)
/-- Source: freer2026_exchangeability_martingale,
“Exchangeability/DeFinetti/ViaMartingale/PairLawEquality.lean: phi0_strictMono”. -/
lemma phi0_strictMono (r m : ℕ) (_hr : r ≤ m) : StrictMono (phi0 r m) := by
  intro i j hij
  simp only [phi0]
  by_cases hi : i < r
  · by_cases hj : j < r
    · simp [hi, hj, hij]
    · simp only [hi, ite_true, hj, ite_false]
      omega
  · simp only [hi, ite_false]
    have hj : ¬j < r := fun h => hi (Nat.lt_of_lt_of_le hij (Nat.le_of_lt h))
    simp only [hj, ite_false]
    omega
/-- Source: freer2026_exchangeability_martingale,
“Exchangeability/DeFinetti/ViaMartingale/PairLawEquality.lean: phi1_strictMono”. -/
lemma phi1_strictMono (r m : ℕ) (_hr : r ≤ m) : StrictMono (phi1 r m) := by
  intro i j hij
  simp only [phi1]
  by_cases hi : i ≤ r
  · by_cases hj : j ≤ r
    · simp [hi, hj, hij]
    · simp only [hi, ite_true, hj, ite_false]
      omega
  · simp only [hi, ite_false]
    have hj : ¬j ≤ r := fun h => hi (Nat.le_trans (Nat.le_of_lt hij) h)
    simp only [hj, ite_false]
    omega
/-- Source: freer2026_exchangeability_martingale,
“Exchangeability/DeFinetti/ViaMartingale/PairLawEquality.lean: pair_law_eq_of_contractable”. -/
lemma pair_law_eq_of_contractable [IsProbabilityMeasure μ]
    {X : ℕ → Ω → α} (hContr : Contractable μ X) (hX : ∀ n, Measurable (X n))
    (r m : ℕ) (hr : r ≤ m) :
    let U := fun ω : Ω => (fun i : Fin r => X i ω)
    let W := shiftRV X (m+1)
    let W' := consRV (fun ω => X r ω) W
    Measure.map (fun ω => (U ω, W ω)) μ =
    Measure.map (fun ω => (U ω, W' ω)) μ := by
  intro U W W'
  let concat : (Fin r → α) × (ℕ → α) → (ℕ → α) := fun ⟨u, w⟩ n =>
    if h : n < r then u ⟨n, h⟩ else w (n - r)
  let split : (ℕ → α) → (Fin r → α) × (ℕ → α) := fun f =>
    (fun i => f i.val, fun n => f (r + n))
  have h_split_concat : ∀ p : (Fin r → α) × (ℕ → α), split (concat p) = p := fun ⟨u, w⟩ => by
    simp only [split, concat, Prod.mk.injEq]
    constructor
    · ext i
      have hi : (i : ℕ) < r := i.isLt
      simp only [hi, dite_true, Fin.eta]
    · ext n
      have h : ¬(r + n < r) := Nat.not_lt.mpr (Nat.le_add_right r n)
      simp only [h, dite_false, Nat.add_sub_cancel_left]
  have h_concat_meas : Measurable concat := by
    apply measurable_pi_iff.mpr
    intro n; by_cases hn : n < r <;> simp only [concat, hn, ↓reduceDIte] <;> fun_prop
  have h_split_meas : Measurable split := by fun_prop
  let seq0 : Ω → ℕ → α := fun ω => concat (U ω, W ω)
  let seq1 : Ω → ℕ → α := fun ω => concat (U ω, W' ω)
  have h_seq0 : ∀ ω n, seq0 ω n = X (phi0 r m n) ω := fun ω n => by
    simp only [seq0, concat, U, W, shiftRV, phi0]
    by_cases hn : n < r
    · simp only [hn, dite_true, ite_true]
    · simp only [hn, dite_false, ite_false]
      congr 1
      omega
  have h_seq1 : ∀ ω n, seq1 ω n = X (phi1 r m n) ω := fun ω n => by
    simp only [seq1, concat, U, W, W', consRV, shiftRV, phi1]
    by_cases hn : n < r
    · have hle : n ≤ r := Nat.le_of_lt hn
      simp only [hn, dite_true, hle, ite_true]
    · simp only [hn, dite_false]
      by_cases hn' : n = r
      · subst hn'; simp only [Nat.sub_self, le_refl, ite_true]
      · have hgt : r < n := Nat.lt_of_le_of_ne (Nat.not_lt.mp hn) (Ne.symm hn')
        simp only [Nat.not_le.mpr hgt, ite_false]
        obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt hgt
        subst hk
        have h_idx_eq : (r + k + 1) - r = k + 1 := by omega
        have h_final : m + 1 + k = (r + k + 1) + (m - r) := by omega
        conv_lhs => simp only [consRV, shiftRV, h_idx_eq]
        conv_rhs => rw [← h_final]
  have hU_meas : Measurable U := by fun_prop
  have hW_meas : Measurable W := by fun_prop
  have hW'_meas : Measurable W' := by
    simpa [W'] using
      (measurable_consRV (x := fun ω => X r ω) (t := W) (hX r) hW_meas)
  have hseq0_meas : Measurable seq0 := h_concat_meas.comp (hU_meas.prodMk hW_meas)
  have hseq1_meas : Measurable seq1 := h_concat_meas.comp (hU_meas.prodMk hW'_meas)
  have h_marginals : ∀ k (S : Set (Fin k → α)), MeasurableSet S →
      Measure.map (prefixProj (α := α) k) (Measure.map seq0 μ) S =
      Measure.map (prefixProj (α := α) k) (Measure.map seq1 μ) S := fun k S hS => by
    rw [Measure.map_map (measurable_prefixProj (α := α)) hseq0_meas,
        Measure.map_map (measurable_prefixProj (α := α)) hseq1_meas]
    have hcomp0 : prefixProj (α := α) k ∘ seq0 = fun ω (i : Fin k) => X (phi0 r m i) ω :=
      funext fun ω => funext fun i => h_seq0 ω i
    have hcomp1 : prefixProj (α := α) k ∘ seq1 = fun ω (i : Fin k) => X (phi1 r m i) ω :=
      funext fun ω => funext fun i => h_seq1 ω i
    rw [hcomp0, hcomp1]
    exact congrArg (· S) (hContr.allStrictMono_eq k
      (fun i : Fin k => phi0 r m i.val) (fun i : Fin k => phi1 r m i.val)
      (fun i j hij => phi0_strictMono r m hr hij) (fun i j hij => phi1_strictMono r m hr hij))
  have : IsProbabilityMeasure (Measure.map seq0 μ) := by infer_instance
  have : IsProbabilityMeasure (Measure.map seq1 μ) := by infer_instance
  have h_seq_eq : Measure.map seq0 μ = Measure.map seq1 μ :=
    Exchangeability.measure_eq_of_fin_marginals_eq_prob (α := α) h_marginals
  have h0 : Measure.map (fun ω => (U ω, W ω)) μ = Measure.map (split ∘ seq0) μ :=
    congrArg (Measure.map · μ) <| funext fun ω => (h_split_concat (U ω, W ω)).symm
  have h1 : Measure.map (fun ω => (U ω, W' ω)) μ = Measure.map (split ∘ seq1) μ :=
    congrArg (Measure.map · μ) <| funext fun ω => (h_split_concat (U ω, W' ω)).symm
  rw [h0, h1]
  rw [← Measure.map_map h_split_meas hseq0_meas, ← Measure.map_map h_split_meas hseq1_meas]
  rw [h_seq_eq]
/-- Source: freer2026_exchangeability_martingale,
“Exchangeability/DeFinetti/ViaMartingale/PairLawEquality.lean:
condExp_indicator_eq_of_contractable”. -/
lemma condExp_indicator_eq_of_contractable
    {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [StandardBorelSpace α]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → α}
    (hContr : Contractable μ X)
    (hX_meas : ∀ n, Measurable (X n))
    {r m : ℕ} (hrm : r ≤ m)
    {A : Set (Fin r → α)} (hA : MeasurableSet A) :
    let U := fun ω : Ω => (fun i : Fin r => X i ω)
    let W := shiftRV X (m+1)
    let W' := consRV (fun ω => X r ω) W
    μ[Set.indicator (U ⁻¹' A) (fun _ => (1 : ℝ)) | MeasurableSpace.comap W' inferInstance]
      =ᵐ[μ]
    μ[Set.indicator (U ⁻¹' A) (fun _ => (1 : ℝ)) | MeasurableSpace.comap W inferInstance] := by
  let U := fun ω : Ω => (fun i : Fin r => X i ω)
  let W := shiftRV X (m+1)
  let W' := consRV (fun ω => X r ω) W
  have hU : Measurable U := by fun_prop
  have hW : Measurable W := by fun_prop
  have hW' : Measurable W' := by
    simpa [W'] using
      (measurable_consRV (x := fun ω => X r ω) (t := W) (hX_meas r) hW)
  exact condExp_indicator_eq_of_law_eq_of_comap_le U W W' hU hW hW'
    (pair_law_eq_of_contractable hContr hX_meas r m hrm)
    (comap_le_comap_consRV (fun ω => X r ω) W) hA
/-- Source: freer2026_exchangeability_martingale,
“Exchangeability/DeFinetti/ViaMartingale/PairLawEquality.lean: comap_consRV_eq_sup”. -/
lemma comap_consRV_eq_sup
    {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    (x : Ω → α) (t : Ω → ℕ → α) :
    MeasurableSpace.comap (consRV x t) inferInstance =
    MeasurableSpace.comap x inferInstance ⊔ MeasurableSpace.comap t inferInstance := by
  apply le_antisymm
  · intro s hs
    obtain ⟨S, hS_meas, rfl⟩ := hs
    let consSeq : α × (ℕ → α) → (ℕ → α) := fun p =>
      consRV (x := fun q : α × (ℕ → α) => q.1)
        (t := fun q : α × (ℕ → α) => q.2) p
    have h_factor : consRV x t = consSeq ∘ (fun ω => (x ω, t ω)) := by
      ext ω n
      cases n <;> simp [Function.comp_apply, consSeq, consRV]
    have h_consSeq_meas : Measurable consSeq := by fun_prop
    rw [h_factor, Set.preimage_comp]
    have hT : MeasurableSet (consSeq ⁻¹' S) := h_consSeq_meas hS_meas
    have h_pair_meas : @Measurable Ω (α × (ℕ → α))
        (MeasurableSpace.comap x inferInstance ⊔ MeasurableSpace.comap t inferInstance)
        (MeasurableSpace.prod inferInstance inferInstance)
        (fun ω => (x ω, t ω)) := by
      apply Measurable.prod
      · have hx : @Measurable Ω α (MeasurableSpace.comap x inferInstance) inferInstance x :=
          Measurable.of_comap_le le_rfl
        exact Measurable.mono hx le_sup_left le_rfl
      · have ht : @Measurable Ω (ℕ → α) (MeasurableSpace.comap t inferInstance) inferInstance t :=
          Measurable.of_comap_le le_rfl
        exact Measurable.mono ht le_sup_right le_rfl
    exact h_pair_meas hT
  · apply sup_le
    · intro s hs
      obtain ⟨S, hS_meas, rfl⟩ := hs
      exact ⟨{f | f 0 ∈ S}, measurable_pi_apply 0 hS_meas, by ext ω; simp [consRV]⟩
    · exact comap_le_comap_consRV x t
/-- Source: freer2026_exchangeability_martingale,
“Exchangeability/DeFinetti/ViaMartingale/PairLawEquality.lean:
condExp_Xr_indicator_eq_of_contractable”. -/
lemma condExp_Xr_indicator_eq_of_contractable
    {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [StandardBorelSpace α]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → α}
    (hContr : Contractable μ X)
    (hX_meas : ∀ n, Measurable (X n))
    {r m : ℕ} (hrm : r ≤ m)
    {B : Set α} (hB : MeasurableSet B) :
    let Y := X r
    let U := fun ω : Ω => (fun i : Fin r => X i ω)
    let W := shiftRV X (m+1)
    μ[Set.indicator (Y ⁻¹' B) (fun _ => (1 : ℝ))
       | MeasurableSpace.comap U inferInstance ⊔ MeasurableSpace.comap W inferInstance]
      =ᵐ[μ]
    μ[Set.indicator (Y ⁻¹' B) (fun _ => (1 : ℝ))
       | MeasurableSpace.comap W inferInstance] := by
  intro Y U W
  let W' := consRV (fun ω => X r ω) W
  have h_pair := pair_law_eq_of_contractable hContr hX_meas r m hrm
  have h_le : MeasurableSpace.comap W inferInstance ≤ MeasurableSpace.comap W' inferInstance :=
    comap_le_comap_consRV (fun ω => X r ω) W
  have hU_meas : Measurable U := by fun_prop
  have hW_meas : Measurable W := by fun_prop
  have hW'_meas : Measurable W' := by
    simpa [W'] using
      (measurable_consRV (x := fun ω => X r ω) (t := W) (hX_meas r) hW_meas)
  have h_CI_UXrW : CondIndep μ U (X r) W := by
    intro A_U B_Xr hA_U hB_Xr
    have h_drop_raw :
        μ[Set.indicator (U ⁻¹' A_U) (fun _ => (1 : ℝ)) | MeasurableSpace.comap W' inferInstance]
        =ᵐ[μ]
        μ[Set.indicator (U ⁻¹' A_U) (fun _ => (1 : ℝ)) | MeasurableSpace.comap W inferInstance] :=
      condExp_indicator_eq_of_law_eq_of_comap_le U W W' hU_meas hW_meas hW'_meas h_pair h_le hA_U
    let mW : MeasurableSpace Ω := MeasurableSpace.comap W inferInstance
    let mW' : MeasurableSpace Ω := MeasurableSpace.comap W' inferInstance
    let indA := (U ⁻¹' A_U).indicator (fun _ => (1 : ℝ))
    let indB := ((X r) ⁻¹' B_Xr).indicator (fun _ => (1 : ℝ))
    have h_drop : μ[indA | mW'] =ᵐ[μ] μ[indA | mW] := h_drop_raw
    have hmW_le : mW ≤ _ := measurable_iff_comap_le.mp hW_meas
    have hmW'_le : mW' ≤ _ := measurable_iff_comap_le.mp hW'_meas
    have hσW : SigmaFinite (μ.trim hmW_le) :=
      (inferInstance : IsFiniteMeasure (μ.trim hmW_le)).toSigmaFinite
    have hσW' : SigmaFinite (μ.trim hmW'_le) :=
      (inferInstance : IsFiniteMeasure (μ.trim hmW'_le)).toSigmaFinite
    have hIndA_int : Integrable indA μ :=
      (integrable_const 1).indicator (hA_U.preimage hU_meas)
    have hIndB_int : Integrable indB μ :=
      (integrable_const 1).indicator (hB_Xr.preimage (hX_meas r))
    have hProd_int : Integrable (indA * indB) μ := by
      have hIndA_bdd : ∀ᵐ x ∂μ, ‖indA x‖ ≤ 1 := .of_forall fun x => norm_indicator_one_le _ x
      exact hIndB_int.bdd_mul hIndA_int.aestronglyMeasurable hIndA_bdd
    have hXr_mW'_meas : @Measurable Ω α mW' _ (X r) := by
      have hW'_ident : @Measurable Ω (ℕ → α) mW' _ W' := measurable_iff_comap_le.mpr le_rfl
      have h0_meas : @Measurable Ω α mW' _ (fun ω => W' ω 0) :=
        @Measurable.comp Ω (ℕ → α) α mW' _ _ (fun f => f 0) W'
          (measurable_pi_apply 0) hW'_ident
      have h_eq : (X r) = (fun ω => W' ω 0) := funext fun ω => by simp only [W', consRV]
      rw [h_eq]
      exact h0_meas
    have hIndB_mW'_meas : @Measurable Ω ℝ mW' _ indB :=
      (measurable_const.indicator hB_Xr).comp hXr_mW'_meas
    have hIndB_stronglyMeas_mW' : StronglyMeasurable[mW'] indB :=
      hIndB_mW'_meas.stronglyMeasurable
    have h_tower_prod : μ[μ[indA * indB | mW'] | mW] =ᵐ[μ] μ[indA * indB | mW] :=
      condExp_condExp_of_le h_le hmW'_le
    have h_step1 : μ[indA * indB | mW'] =ᵐ[μ] μ[indA | mW'] * indB :=
      condExp_mul_of_stronglyMeasurable_right hIndB_stronglyMeas_mW' hProd_int hIndA_int
    have h_step2 : μ[indA | mW'] * indB =ᵐ[μ] μ[indA | mW] * indB := by
      filter_upwards [h_drop] with ω hω
      simp only [Pi.mul_apply]
      rw [hω]
    have h_step12 : μ[indA * indB | mW'] =ᵐ[μ] μ[indA | mW] * indB :=
      h_step1.trans h_step2
    have h_step3 : μ[indA * indB | mW] =ᵐ[μ] μ[μ[indA | mW] * indB | mW] :=
      h_tower_prod.symm.trans (condExp_congr_ae h_step12)
    have hCondExpA_stronglyMeas : StronglyMeasurable[mW] (μ[indA | mW]) :=
      stronglyMeasurable_condExp
    have hIndB_bdd : ∀ᵐ x ∂μ, ‖indB x‖ ≤ 1 := .of_forall fun x => norm_indicator_one_le _ x
    have h_prod_condA_indB_int : Integrable (μ[indA | mW] * indB) μ := by
      convert integrable_condExp.bdd_mul hIndB_int.aestronglyMeasurable hIndB_bdd using 2
      exact mul_comm _ _
    have h_step4 : μ[μ[indA | mW] * indB | mW] =ᵐ[μ] μ[indA | mW] * μ[indB | mW] :=
      condExp_mul_of_stronglyMeasurable_left hCondExpA_stronglyMeas h_prod_condA_indB_int hIndB_int
    exact h_step3.trans h_step4
  have h_CI_XrUW : CondIndep μ (X r) U W := (condIndep_symm μ U (X r) W).mp h_CI_UXrW
  have h_sigma_eq : MeasurableSpace.comap U inferInstance ⊔ MeasurableSpace.comap W inferInstance =
                    MeasurableSpace.comap (fun ω => (U ω, W ω)) inferInstance :=
    (MeasurableSpace.comap_prodMk U W).symm
  rw [h_sigma_eq]
  exact condExp_project_of_condIndep μ (X r) U W (hX_meas r) hU_meas hW_meas h_CI_XrUW hB
end Exchangeability.DeFinetti.ViaMartingale
end
end Rhone.Coalescent.External
