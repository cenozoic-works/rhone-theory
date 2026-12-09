/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Rhone.Analysis.ConfluentExponentialSum
public import Rhone.Statistics.Identifiability.NeutralEpochs.BoundedEpochStability
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! # Full column rank of the canonical neutral epoch Jacobian -/

@[expose] public section

namespace Rhone.Statistics.Identifiability

open Coalescent Finset Matrix
open scoped NNReal

def cutoffProjection {K : ℕ} (j : Fin K) : NeutralEpochCoordinates K →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj j).comp (ContinuousLinearMap.fst ℝ _ _)

def sizeProjection {K : ℕ} (j : Fin (K + 1)) : NeutralEpochCoordinates K →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj j).comp (ContinuousLinearMap.snd ℝ _ _)

noncomputable def canonicalEpochScaledClockDifferential {K : ℕ} (p : NeutralEpochCoordinates K)
    (r : ℝ) : NeutralEpochCoordinates K →L[ℝ] ℝ :=
  sizeProjection 0 + ∑ j : Fin K,
    ((p.2 j.succ - p.2 j.castSucc) •
        (Real.exp (-p.1 j * r) • ((-r) • cutoffProjection j)) +
      Real.exp (-p.1 j * r) • (sizeProjection j.succ - sizeProjection j.castSucc))

theorem canonicalEpochScaledClockDifferential_apply {K : ℕ}
    (p v : NeutralEpochCoordinates K) (r : ℝ) :
    canonicalEpochScaledClockDifferential p r v = v.2 0 +
      ∑ j : Fin K, (v.2 j.succ - v.2 j.castSucc -
        r * (p.2 j.succ - p.2 j.castSucc) * v.1 j) * Real.exp (-p.1 j * r) := by
  unfold canonicalEpochScaledClockDifferential
  simp only [_root_.add_apply, _root_.sum_apply]
  congr 1
  apply sum_congr rfl
  intro j _
  simp only [_root_.smul_apply, _root_.sub_apply, smul_eq_mul]
  change _ * (Real.exp (-p.1 j * r) * (-r * v.1 j)) +
    Real.exp (-p.1 j * r) * (v.2 j.succ - v.2 j.castSucc) = _
  ring

private theorem hasFDerivAt_canonicalEpochScaledClockMoment {K : ℕ}
    (p : NeutralEpochCoordinates K) (r : ℝ) :
    HasFDerivAt (fun q => canonicalEpochJumpFunctional q (fun x => Real.exp (x * r)))
      (canonicalEpochScaledClockDifferential p r) p := by
  have h₀ : HasFDerivAt (fun q : NeutralEpochCoordinates K => q.2 0) (sizeProjection 0) p :=
    (sizeProjection 0).hasFDerivAt
  have hj (j : Fin K) :
      HasFDerivAt (fun q : NeutralEpochCoordinates K =>
        (q.2 j.succ - q.2 j.castSucc) * Real.exp (-q.1 j * r))
        ((p.2 j.succ - p.2 j.castSucc) •
            (Real.exp (-p.1 j * r) • ((-r) • cutoffProjection j)) +
          Real.exp (-p.1 j * r) • (sizeProjection j.succ - sizeProjection j.castSucc)) p := by
    have hsize₁ : HasFDerivAt (fun q : NeutralEpochCoordinates K => q.2 j.succ)
        (sizeProjection j.succ) p := (sizeProjection j.succ).hasFDerivAt
    have hsize₀ : HasFDerivAt (fun q : NeutralEpochCoordinates K => q.2 j.castSucc)
        (sizeProjection j.castSucc) p := (sizeProjection j.castSucc).hasFDerivAt
    have hcut : HasFDerivAt (fun q : NeutralEpochCoordinates K => q.1 j)
        (cutoffProjection j) p := (cutoffProjection j).hasFDerivAt
    have harg : HasFDerivAt (fun q : NeutralEpochCoordinates K => -q.1 j * r)
        ((-r) • cutoffProjection j) p := by
      convert hcut.const_smul (-r) using 1
      funext q
      change -q.1 j * r = -r * q.1 j
      ring
    exact (hsize₁.sub hsize₀).mul harg.exp
  have hsum := HasFDerivAt.fun_sum (u := univ) fun j (_ : j ∈ univ) => hj j
  have h := h₀.add hsum
  change HasFDerivAt (fun q : NeutralEpochCoordinates K => q.2 0 +
    ∑ i, (q.2 i.succ - q.2 i.castSucc) * Real.exp (-q.1 i * r))
    (canonicalEpochScaledClockDifferential p r) p at h
  simpa only [canonicalEpochJumpFunctional, zero_mul, Real.exp_zero, mul_one] using h

theorem hasFDerivAt_canonicalEpochClockMoment {K : ℕ} (p : NeutralEpochCoordinates K) (r : ℝ) :
    HasFDerivAt (fun q => canonicalEpochClockMoment q r)
      ((1 / r) • canonicalEpochScaledClockDifferential p r) p := by
  convert (hasFDerivAt_canonicalEpochScaledClockMoment p r).const_mul (1 / r) using 1
  funext q
  simp [canonicalEpochClockMoment, div_eq_mul_inv, mul_comm]

private noncomputable def liftNodeCoefficients {K : ℕ} (b c : Fin K → ℝ) (x : ℝ) : ℝ :=
  ∑ j, if b j = x then c j else 0

private theorem liftNodeCoefficients_apply {K : ℕ} {b : Fin K → ℝ}
    (hb : Function.Injective b) (c : Fin K → ℝ) (j : Fin K) :
    liftNodeCoefficients b c (b j) = c j := by
  unfold liftNodeCoefficients
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    exact ite_eq_right (fun he => hij (hb he))
  · simp

private theorem canonicalEpochScaledClockDifferential_eq_zero_of_samples {K m : ℕ}
    {p : NeutralEpochCoordinates K} (hp : IsCanonicalEpochCoordinates p)
    (r : Fin m → ℝ) (hr : Function.Injective r) (hm : 2 * K + 1 ≤ m)
    {v : NeutralEpochCoordinates K}
    (hv : ∀ j, canonicalEpochScaledClockDifferential p (r j) v = 0) :
    v = 0 := by
  classical
  let b (j : Fin K) := -p.1 j
  let c (j : Fin K) := v.2 j.succ - v.2 j.castSucc
  let d (j : Fin K) := -((p.2 j.succ - p.2 j.castSucc) * v.1 j)
  let C := liftNodeCoefficients b c
  let D := liftNodeCoefficients b d
  let S := univ.image b
  let R := univ.image r
  have hb : Function.Injective b := neg_injective.comp hp.cutoff_strictMono.injective
  have h0 : (0 : ℝ) ∉ S := by
    intro hx
    obtain ⟨j, _, hj⟩ := mem_image.mp hx
    exact (neg_ne_zero.mpr (hp.cutoff_pos j).ne') hj
  have hcard : 2 * S.card + 1 ≤ R.card := by
    unfold S R
    rw [Finset.card_image_of_injective _ hb, Finset.card_image_of_injective _ hr,
      card_univ, card_univ, Fintype.card_fin, Fintype.card_fin]
    exact hm
  have hz (x : ℝ) (hx : x ∈ R) : affineExponentialSum S 0 (v.2 0) C D x = 0 := by
    obtain ⟨i, _, rfl⟩ := mem_image.mp hx
    have he := hv i
    rw [canonicalEpochScaledClockDifferential_apply] at he
    unfold affineExponentialSum S
    rw [Finset.sum_image (fun _ _ _ _ h => hb h), zero_mul, Real.exp_zero, mul_one]
    simp_rw [C, D, liftNodeCoefficients_apply hb]
    rw [← he]
    congr 1
    apply sum_congr rfl
    intro j _
    unfold b c d
    ring
  obtain ⟨hinit, hCD⟩ :=
    affineExponentialSum_coeff_eq_zero_of_card S R 0 (v.2 0) C D h0 hcard hz
  have hj (j : Fin K) : c j = 0 ∧ d j = 0 := by
    have h := hCD (b j) (mem_image_of_mem b (mem_univ j))
    simpa only [C, D, liftNodeCoefficients_apply hb] using h
  have hcut (j : Fin K) : v.1 j = 0 := by
    have h := neg_eq_zero.mp (hj j).2
    exact (mul_eq_zero.mp h).resolve_left (hp.jump_ne_zero j)
  have hsize (i : ℕ) (hi : i < K + 1) : v.2 ⟨i, hi⟩ = 0 := by
    induction i with
    | zero => exact hinit
    | succ i ih =>
        let j : Fin K := ⟨i, by omega⟩
        have hdiff : v.2 j.succ - v.2 j.castSucc = 0 := (hj j).1
        have hlow : v.2 j.castSucc = 0 := ih (by omega)
        have hnow : v.2 j.succ = 0 := by linarith only [hdiff, hlow]
        exact hnow
  exact Prod.ext (funext hcut) (funext fun i => hsize i.val i.isLt)

theorem canonicalEpochClockJacobian_injective {K m : ℕ}
    {p : NeutralEpochCoordinates K} (hp : IsCanonicalEpochCoordinates p)
    (r : Fin m → ℝ) (hr : Function.Injective r) (hpos : ∀ i, 0 < r i) (hm : 2 * K + 1 ≤ m) :
    Function.Injective (ContinuousLinearMap.pi fun i =>
      (1 / r i) • canonicalEpochScaledClockDifferential p (r i)) := by
  intro u v h
  have hz (i : Fin m) : canonicalEpochScaledClockDifferential p (r i) (u - v) = 0 := by
    have hi := congrFun h i
    change (1 / r i) * canonicalEpochScaledClockDifferential p (r i) u =
      (1 / r i) * canonicalEpochScaledClockDifferential p (r i) v at hi
    rw [map_sub, mul_left_cancel₀ (one_div_ne_zero (hpos i).ne') hi, sub_self]
  exact sub_eq_zero.mp (canonicalEpochScaledClockDifferential_eq_zero_of_samples hp r hr hm hz)

private theorem kingmanRateGrid_injective (m : ℕ) :
    Function.Injective (fun j : Fin m => (coalRate ((j : ℕ) + 2) : ℝ)) := by
  have hs : StrictMono fun j : ℕ => (coalRate (j + 2) : ℝ) := by
    apply strictMono_nat_of_lt_succ
    intro j
    rw [coalRate_cast_eq_choose, coalRate_cast_eq_choose]
    have he : (j + 1 + 2).choose 2 = (j + 2).choose 1 + (j + 2).choose 2 := by
      rw [show j + 1 + 2 = j + 2 + 1 by omega, Nat.choose_succ_succ]
    exact_mod_cast (show (j + 2).choose 2 < (j + 1 + 2).choose 2 by
      rw [he, Nat.choose_one_right]
      omega)
  exact fun _ _ h => Fin.ext (hs.injective h)

private noncomputable def meanSfsLinearMap (m : ℕ) (θ : ℝ≥0) :
    (Fin m → ℝ) →L[ℝ] (Fin m → ℝ) :=
  (kingmanClockToSfsMatrix m θ).mulVecLin.toContinuousLinearMap

private theorem hasFDerivAt_canonicalEpochMeanSfs {K : ℕ}
    (p : NeutralEpochCoordinates K) (m : ℕ) (θ : ℝ≥0) :
    HasFDerivAt (canonicalEpochMeanSfs (K := K) m θ)
      ((meanSfsLinearMap m θ).comp
        (ContinuousLinearMap.pi fun i : Fin m =>
          (1 / (coalRate ((i : ℕ) + 2) : ℝ)) •
            canonicalEpochScaledClockDifferential p (coalRate ((i : ℕ) + 2)))) p := by
  let r (i : Fin m) : ℝ := (coalRate ((i : ℕ) + 2) : ℝ)
  have hderiv := hasFDerivAt_pi.mpr (fun i => hasFDerivAt_canonicalEpochClockMoment p (r i))
  exact (meanSfsLinearMap m θ).hasFDerivAt.comp p hderiv

theorem canonicalEpochMeanSfs_fderiv_apply {K : ℕ} (m : ℕ) (θ : ℝ≥0)
    (p v : NeutralEpochCoordinates K) :
    fderiv ℝ (canonicalEpochMeanSfs (K := K) m θ) p v =
      kingmanClockToSfsMatrix m θ *ᵥ (fun i =>
        (1 / (coalRate ((i : ℕ) + 2) : ℝ)) *
          canonicalEpochScaledClockDifferential p (coalRate ((i : ℕ) + 2)) v) := by
  rw [(hasFDerivAt_canonicalEpochMeanSfs p m θ).fderiv]
  rfl

theorem canonicalEpochMeanSfs_fderiv_injective {K m : ℕ}
    {p : NeutralEpochCoordinates K} (hp : IsCanonicalEpochCoordinates p)
    (hm : 2 * K + 1 ≤ m) (θ : ℝ≥0) (hθ : (θ : ℝ) ≠ 0) :
    Function.Injective (fderiv ℝ (canonicalEpochMeanSfs (K := K) m θ) p) := by
  let r (i : Fin m) : ℝ := (coalRate ((i : ℕ) + 2) : ℝ)
  let L := meanSfsLinearMap m θ
  let J : NeutralEpochCoordinates K →L[ℝ] Fin m → ℝ :=
    ContinuousLinearMap.pi (fun i => (1 / r i) • canonicalEpochScaledClockDifferential p (r i))
  have h := hasFDerivAt_canonicalEpochMeanSfs p m θ
  change HasFDerivAt (canonicalEpochMeanSfs (K := K) m θ) (L.comp J) p at h
  rw [h.fderiv]
  have hL : Function.Injective L :=
    Matrix.mulVec_injective_of_isUnit
      ((kingmanClockToSfsMatrix m θ).isUnit_iff_isUnit_det.mpr
        (isUnit_det_kingmanClockToSfsMatrix m hθ))
  have hpos (i : Fin m) : 0 < r i := by
    unfold r
    exact_mod_cast (coalRate_pos (by omega : 2 ≤ (i : ℕ) + 2))
  exact hL.comp (canonicalEpochClockJacobian_injective hp r
    (kingmanRateGrid_injective m) hpos hm)

theorem continuous_canonicalEpochMeanSfs_fderiv_apply {K : ℕ} (m : ℕ) (θ : ℝ≥0) :
    Continuous (fun pv : NeutralEpochCoordinates K × NeutralEpochCoordinates K =>
      fderiv ℝ (canonicalEpochMeanSfs (K := K) m θ) pv.1 pv.2) := by
  have hc (r : ℝ) : Continuous (fun pv : NeutralEpochCoordinates K × NeutralEpochCoordinates K =>
      canonicalEpochScaledClockDifferential pv.1 r pv.2) := by
    simp_rw [canonicalEpochScaledClockDifferential_apply]
    exact Continuous.add (by fun_prop) (continuous_finsetSum _ fun j _ => by fun_prop)
  apply continuous_pi
  intro k
  simp_rw [canonicalEpochMeanSfs_fderiv_apply]
  change Continuous (fun pv : NeutralEpochCoordinates K × NeutralEpochCoordinates K =>
    ∑ j : Fin m, kingmanClockToSfsMatrix m θ k j *
      ((1 / (coalRate ((j : ℕ) + 2) : ℝ)) *
        canonicalEpochScaledClockDifferential pv.1 (coalRate ((j : ℕ) + 2)) pv.2))
  exact continuous_finsetSum _ fun j _ =>
    continuous_const.mul (continuous_const.mul (hc _))

theorem canonicalEpochMeanSfs_box_jacobian_unit_lower_bound (K m : ℕ)
    (hm : 2 * K + 1 ≤ m) (θ : ℝ≥0) (hθ : (θ : ℝ) ≠ 0)
    (gap maxCut minSize maxSize minJump : ℝ)
    (hgap : 0 < gap) (hsize : 0 < minSize) (hjump : 0 < minJump) :
    ∃ b > (0 : ℝ), ∀ p ∈ neutralEpochCoordinateBox K gap maxCut minSize maxSize minJump,
      ∀ v : NeutralEpochCoordinates K, ‖v‖ = 1 →
        b ≤ ‖fderiv ℝ (canonicalEpochMeanSfs (K := K) m θ) p v‖ := by
  let B := neutralEpochCoordinateBox K gap maxCut minSize maxSize minJump
  let S := B ×ˢ Metric.sphere (0 : NeutralEpochCoordinates K) 1
  have hS : IsCompact S :=
    (isCompact_neutralEpochCoordinateBox K ..).prod (isCompact_sphere _ _)
  let A (pv : NeutralEpochCoordinates K × NeutralEpochCoordinates K) :=
    ‖fderiv ℝ (canonicalEpochMeanSfs (K := K) m θ) pv.1 pv.2‖
  have hA : Continuous A := (continuous_canonicalEpochMeanSfs_fderiv_apply m θ).norm
  by_cases hnon : S.Nonempty
  · obtain ⟨pv, hpv, hmin⟩ := hS.exists_isMinOn hnon hA.continuousOn
    have hcanon := isCanonicalEpochCoordinates_of_mem_box hgap hsize hjump hpv.1
    have hfn := canonicalEpochMeanSfs_fderiv_injective hcanon hm θ hθ
    have hv : ‖pv.2‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using hpv.2
    have hne : pv.2 ≠ 0 := by
      intro hz
      rw [hz, norm_zero] at hv
      norm_num at hv
    have hb : 0 < A pv := by
      apply norm_pos_iff.mpr
      intro hz
      exact hne (hfn (hz.trans (map_zero _).symm))
    refine ⟨A pv, hb, fun p hp v hv => ?_⟩
    have hmem : (p, v) ∈ S := ⟨hp, by simpa only [Metric.mem_sphere, dist_zero_right] using hv⟩
    exact hmin hmem
  · refine ⟨1, by norm_num, fun p hp v hv => ?_⟩
    have hmem : (p, v) ∈ S := ⟨hp, by simpa only [Metric.mem_sphere, dist_zero_right] using hv⟩
    exact (hnon ⟨_, hmem⟩).elim

theorem canonicalEpochMeanSfs_box_jacobian_lower_bound (K m : ℕ)
    (hm : 2 * K + 1 ≤ m) (θ : ℝ≥0) (hθ : (θ : ℝ) ≠ 0)
    (gap maxCut minSize maxSize minJump : ℝ)
    (hgap : 0 < gap) (hsize : 0 < minSize) (hjump : 0 < minJump) :
    ∃ b > (0 : ℝ), ∀ p ∈ neutralEpochCoordinateBox K gap maxCut minSize maxSize minJump,
      ∀ v : NeutralEpochCoordinates K,
        b * ‖v‖ ≤ ‖fderiv ℝ (canonicalEpochMeanSfs (K := K) m θ) p v‖ := by
  obtain ⟨b, hb, h⟩ := canonicalEpochMeanSfs_box_jacobian_unit_lower_bound K m hm θ hθ
    gap maxCut minSize maxSize minJump hgap hsize hjump
  refine ⟨b, hb, fun p hp v => ?_⟩
  by_cases hv : v = 0
  · simp [hv]
  have hν : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hsame : ‖‖v‖⁻¹ • v‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hν.le), inv_mul_cancel₀ hν.ne']
  have hn := h p hp (‖v‖⁻¹ • v) hsame
  rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hν.le),
    inv_mul_eq_div] at hn
  exact (le_div_iff₀ hν).mp hn

theorem canonicalEpochMeanSfs_fderiv_injective_iff {K m : ℕ}
    {p : NeutralEpochCoordinates K} (hp : IsCanonicalEpochCoordinates p)
    (θ : ℝ≥0) (hθ : (θ : ℝ) ≠ 0) :
    Function.Injective (fderiv ℝ (canonicalEpochMeanSfs (K := K) m θ) p) ↔ 2 * K + 1 ≤ m := by
  constructor
  · intro h
    have hdim := LinearMap.finrank_le_finrank_of_injective
      (f := (fderiv ℝ (canonicalEpochMeanSfs (K := K) m θ) p).toLinearMap) h
    change Module.finrank ℝ ((Fin K → ℝ) × (Fin (K + 1) → ℝ)) ≤ Module.finrank ℝ (Fin m → ℝ)
      at hdim
    rw [Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_fin_fun,
      Module.finrank_fin_fun] at hdim
    omega
  · intro hm
    exact canonicalEpochMeanSfs_fderiv_injective hp hm θ hθ

end Rhone.Statistics.Identifiability
