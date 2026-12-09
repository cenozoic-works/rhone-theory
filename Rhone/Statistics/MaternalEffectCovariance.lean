/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Probability.Moments.Variance
public import Mathlib.Data.Matrix.Basic
public import Rhone.Statistics.Relatives
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Parent–offspring covariance in a linear maternal-effect model -/

@[expose] public section

namespace Rhone.Statistics.MaternalEffectCovariance

open MeasureTheory ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

noncomputable def offspring (m : ℝ) (aDam aSire pDam residual : Ω → ℝ) : Ω → ℝ :=
  (1 / 2 : ℝ) • (aDam + aSire) + m • pDam + residual

theorem covariance_offspring {m : ℝ} {aDam aSire pDam residual z : Ω → ℝ}
    (ha : MemLp aDam 2 μ) (hb : MemLp aSire 2 μ) (hp : MemLp pDam 2 μ)
    (hr : MemLp residual 2 μ) (hz : MemLp z 2 μ) :
    cov[offspring m aDam aSire pDam residual, z; μ] =
      (cov[aDam, z; μ] + cov[aSire, z; μ]) / 2 + m * cov[pDam, z; μ] +
        cov[residual, z; μ] := by
  rw [offspring, covariance_add_left (((ha.add hb).const_smul _).add (hp.const_smul _)) hr hz,
    covariance_add_left ((ha.add hb).const_smul _) (hp.const_smul _) hz,
    covariance_smul_left, covariance_smul_left, covariance_add_left ha hb hz]
  ring

theorem parent_covariances {m : ℝ} {aDam aSire pDam pSire residual : Ω → ℝ}
    (ha : MemLp aDam 2 μ) (hb : MemLp aSire 2 μ) (hp : MemLp pDam 2 μ)
    (hq : MemLp pSire 2 μ) (hr : MemLp residual 2 μ)
    (hDam : cov[aDam, pDam; μ] = cov[aSire, pSire; μ])
    (hCrossDam : cov[aSire, pDam; μ] = 0) (hCrossSire : cov[aDam, pSire; μ] = 0)
    (hPair : cov[pDam, pSire; μ] = 0)
    (hResDam : cov[residual, pDam; μ] = 0)
    (hResSire : cov[residual, pSire; μ] = 0) :
    cov[offspring m aDam aSire pDam residual, pSire; μ] =
      cov[aDam, pDam; μ] / 2 ∧
    cov[offspring m aDam aSire pDam residual, pDam; μ] -
      cov[offspring m aDam aSire pDam residual, pSire; μ] = m * Var[pDam; μ] := by
  rw [covariance_offspring ha hb hp hr hp, covariance_offspring ha hb hp hr hq,
    hDam, hCrossDam, hCrossSire, hPair, hResDam, hResSire, covariance_self hp.aemeasurable]
  constructor <;> ring

theorem zero_maternal_matches_single_locus {aDam aSire pDam pSire residual : Ω → ℝ}
    (ha : MemLp aDam 2 μ) (hb : MemLp aSire 2 μ) (hp : MemLp pDam 2 μ)
    (hq : MemLp pSire 2 μ) (hr : MemLp residual 2 μ)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (G : Fin 3 → ℝ)
    (hDam : cov[aDam, pDam; μ] = varA p G)
    (hSire : cov[aSire, pSire; μ] = varA p G)
    (hCrossDam : cov[aSire, pDam; μ] = 0) (hCrossSire : cov[aDam, pSire; μ] = 0)
    (hPair : cov[pDam, pSire; μ] = 0)
    (hResDam : cov[residual, pDam; μ] = 0)
    (hResSire : cov[residual, pSire; μ] = 0) :
    cov[offspring 0 aDam aSire pDam residual, pSire; μ] = parentOffspringCov p G ∧
    cov[offspring 0 aDam aSire pDam residual, pDam; μ] = parentOffspringCov p G := by
  have ⟨hs, hd⟩ := parent_covariances (m := 0) ha hb hp hq hr (hDam.trans hSire.symm)
    hCrossDam hCrossSire hPair hResDam hResSire
  rw [parent_offspring_covariance p G hp0 hp1, ← hDam, ← hs]
  exact ⟨rfl, sub_eq_zero.mp (by simpa using hd)⟩

theorem maternal_coefficient_identified {m V d s : ℝ} (hV : V ≠ 0) (h : d - s = m * V) :
    m = (d - s) / V := by
  rw [h, mul_div_cancel_right₀ _ hV]

def StationaryMoments (m A E K V : ℝ) : Prop :=
  K = A + m * K / 2 ∧ V = A + E + m * K + m ^ 2 * V

theorem stationary_moments_of_model {m A E K V : ℝ}
    {aChild pDam env : Ω → ℝ}
    (ha : MemLp aChild 2 μ) (hp : MemLp pDam 2 μ) (he : MemLp env 2 μ)
    (haV : Var[aChild; μ] = A) (hpV : Var[pDam; μ] = V) (heV : Var[env; μ] = E)
    (hMendelian : cov[aChild, pDam; μ] = K / 2)
    (haE : cov[aChild, env; μ] = 0) (hpE : cov[pDam, env; μ] = 0)
    (hk : cov[aChild, aChild + m • pDam + env; μ] = K)
    (hv : Var[aChild + m • pDam + env; μ] = V) :
    StationaryMoments m A E K V := by
  rw [covariance_add_right ha (ha.add (hp.const_smul m)) he,
    covariance_add_right ha ha (hp.const_smul m),
    covariance_smul_right, covariance_self ha.aemeasurable, haV, hMendelian, haE] at hk
  rw [variance_add (ha.add (hp.const_smul m)) he,
    variance_add ha (hp.const_smul m), variance_smul,
    covariance_smul_right, covariance_add_left ha (hp.const_smul m) he,
    covariance_smul_left, haV, hpV, heV, hMendelian, haE, hpE] at hv
  exact ⟨by linarith, by linarith⟩

theorem stationary_moments_iff {m A E K V : ℝ} (hm : |m| < 1) :
    StationaryMoments m A E K V ↔
      K = A / (1 - m / 2) ∧ V = (A + E + m * (A / (1 - m / 2))) / (1 - m ^ 2) := by
  have hbounds := abs_lt.mp hm
  have hK : 1 - m / 2 ≠ 0 := ne_of_gt (by linarith)
  have hV : 1 - m ^ 2 ≠ 0 := ne_of_gt (by nlinarith [sq_abs m])
  rw [StationaryMoments]
  constructor
  · rintro ⟨hk, hv⟩
    have hk' : K = A / (1 - m / 2) := (eq_div_iff hK).2 (by linarith)
    refine ⟨hk', (eq_div_iff hV).2 ?_⟩
    rw [← hk']
    linarith
  · rintro ⟨hk, hv⟩
    have hv' := (eq_div_iff hV).1 hv
    rw [← hk] at hv'
    constructor
    · have := (eq_div_iff hK).1 hk
      linarith
    · linarith

theorem stationary_components_identified {m A E K V d s : ℝ}
    (hV : V ≠ 0) (h : StationaryMoments m A E K V)
    (hs : s = K / 2) (hd : d - s = m * V) :
    let recovered := (d - s) / V
    m = recovered ∧ A = (2 - recovered) * s ∧ E = (1 - recovered ^ 2) * V - (2 + recovered) * s := by
  dsimp
  have hm := maternal_coefficient_identified hV hd
  rw [← hm]
  obtain ⟨hk, hv⟩ := h
  subst s
  exact ⟨rfl, by linarith, by linarith⟩

section MatrixReadout

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem matrix_components_identified
    {maternal phenotypic inverse genetic mixed dam sire : Matrix ι ι ℝ}
    (hInv : phenotypic * inverse = 1)
    (hDam : dam = sire + maternal * phenotypic)
    (hSire : mixed = (2 : ℝ) • sire)
    (hMixed : genetic = mixed * (1 - (1 / 2 : ℝ) • maternal.transpose)) :
    maternal = (dam - sire) * inverse ∧
      genetic = (2 : ℝ) • (sire * (1 - (1 / 2 : ℝ) •
        ((dam - sire) * inverse).transpose)) := by
  have hdiff : dam - sire = maternal * phenotypic := by
    rw [hDam, add_sub_cancel_left]
  have hM : (dam - sire) * inverse = maternal := by
    rw [hdiff, mul_assoc, hInv, mul_one]
  refine ⟨hM.symm, ?_⟩
  rw [hM, hMixed, hSire, smul_mul_assoc]

end MatrixReadout

end Rhone.Statistics.MaternalEffectCovariance
