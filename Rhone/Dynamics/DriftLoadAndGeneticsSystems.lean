/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Topology.Order.IntermediateValue

/-!
# Drift load, polyploidy, haplodiploidy, inversions, epistasis and viscous kin selection

Source: kimura_maruyama_crow1963; kimura1965_continuum; turelli1984; crow_kimura1970;
kirkpatrick_barton2006; cockerham1954; kempthorne1954; taylor1992_viscous. -/

@[expose] public section

namespace Rhone.Dynamics.DriftLoadAndGeneticsSystems

open MeasureTheory Filter Topology

section DriftAndInbreedingLoad

/-- Source: kimura_maruyama_crow1963; wright1931. -/
noncomputable def wrightDensity (θ₁ θ₂ S x : ℝ) : ℝ :=
  x ^ (θ₁ - 1) * (1 - x) ^ (θ₂ - 1) * Real.exp (-S * x)

/-- Source: kimura_maruyama_crow1963; wright1931. -/
noncomputable def wrightPartition (θ₁ θ₂ S : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..1, wrightDensity θ₁ θ₂ S x

/-- Source: kimura_maruyama_crow1963; wright1931. -/
noncomputable def wrightFirstMoment (θ₁ θ₂ S : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..1, x * wrightDensity θ₁ θ₂ S x

/-- Source: kimura_maruyama_crow1963. -/
noncomputable def driftLoad (θ₁ θ₂ S s : ℝ) : ℝ :=
  s * (wrightFirstMoment θ₁ θ₂ S / wrightPartition θ₁ θ₂ S)

private theorem wrightBase_intervalIntegrable_left {θ₁ : ℝ} (hθ₁ : 0 < θ₁) (θ₂ : ℝ) :
    IntervalIntegrable (fun x : ℝ => x ^ (θ₁ - 1) * (1 - x) ^ (θ₂ - 1)) volume 0 (1 / 2) := by
  apply IntervalIntegrable.mul_continuousOn
  · refine intervalIntegral.intervalIntegrable_rpow' ?_
    linarith
  · refine continuousOn_of_forall_continuousAt fun x hx => ?_
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hx
    exact ContinuousAt.rpow (by fun_prop) continuousAt_const (Or.inl (by linarith [hx.2]))

private theorem wrightBase_intervalIntegrable {θ₁ θ₂ : ℝ} (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂) :
    IntervalIntegrable (fun x : ℝ => x ^ (θ₁ - 1) * (1 - x) ^ (θ₂ - 1)) volume 0 1 := by
  refine (wrightBase_intervalIntegrable_left hθ₁ θ₂).trans ?_
  rw [IntervalIntegrable.iff_comp_neg]
  have h := (wrightBase_intervalIntegrable_left hθ₂ θ₁).comp_add_right 1
  have hsym := h.symm
  convert hsym using 1
  · funext x
    have h1 : 1 - (-x) = x + 1 := by ring
    have h2 : 1 - (x + 1) = -x := by ring
    rw [h1, h2, mul_comm]
  · norm_num
  · norm_num

private theorem wrightDensity_intervalIntegrable {θ₁ θ₂ : ℝ} (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂)
    (S : ℝ) : IntervalIntegrable (wrightDensity θ₁ θ₂ S) volume 0 1 := by
  unfold wrightDensity
  exact (wrightBase_intervalIntegrable hθ₁ hθ₂).mul_continuousOn (by fun_prop)

private theorem wrightFirstMoment_intervalIntegrable {θ₁ θ₂ : ℝ} (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂)
    (S : ℝ) : IntervalIntegrable (fun x => x * wrightDensity θ₁ θ₂ S x) volume 0 1 := by
  have h : IntervalIntegrable (fun x => wrightDensity θ₁ θ₂ S x * x) volume 0 1 :=
    (wrightDensity_intervalIntegrable hθ₁ hθ₂ S).mul_continuousOn (g := fun x : ℝ => x)
      (by fun_prop)
  exact h.congr_ae (Filter.Eventually.of_forall fun x => mul_comm _ _)

private theorem wrightDensity_pos {θ₁ θ₂ S x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    0 < wrightDensity θ₁ θ₂ S x := by
  unfold wrightDensity
  exact mul_pos (mul_pos (Real.rpow_pos_of_pos hx0 _) (Real.rpow_pos_of_pos (sub_pos.mpr hx1) _))
    (Real.exp_pos _)

private theorem wrightDensity_nonneg {θ₁ θ₂ S x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    0 ≤ wrightDensity θ₁ θ₂ S x := by
  unfold wrightDensity
  exact mul_nonneg (mul_nonneg (Real.rpow_nonneg hx0 _)
    (Real.rpow_nonneg (sub_nonneg.mpr hx1) _)) (le_of_lt (Real.exp_pos _))

private theorem intervalIntegral_pos_of_nonneg_of_pos_on_sub {f : ℝ → ℝ}
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1)
    (hf : IntervalIntegrable f volume 0 1)
    (hnonneg : ∀ x ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ f x)
    (hcont : ContinuousOn f (Set.Icc a b))
    (hpos : ∀ x ∈ Set.Icc a b, 0 < f x) :
    0 < ∫ x in (0 : ℝ)..1, f x := by
  have h0a : IntervalIntegrable f volume 0 a :=
    hf.mono_set (Set.uIcc_subset_uIcc (Set.left_mem_uIcc)
      (by rw [Set.uIcc_of_le (by norm_num)]; exact ⟨ha, le_trans (le_of_lt hab) hb⟩))
  have hab_int : IntervalIntegrable f volume a b :=
    hf.mono_set (Set.uIcc_subset_uIcc
      (by rw [Set.uIcc_of_le (by norm_num)]; exact ⟨ha, le_trans (le_of_lt hab) hb⟩)
      (by rw [Set.uIcc_of_le (by norm_num)]; exact ⟨le_trans ha (le_of_lt hab), hb⟩))
  have hb1 : IntervalIntegrable f volume b 1 :=
    hf.mono_set (Set.uIcc_subset_uIcc
      (by rw [Set.uIcc_of_le (by norm_num)]; exact ⟨le_trans ha (le_of_lt hab), hb⟩)
      Set.right_mem_uIcc)
  have h0b : IntervalIntegrable f volume 0 b := h0a.trans hab_int
  have hsplit : (∫ x in (0 : ℝ)..1, f x) =
      (∫ x in (0 : ℝ)..a, f x) + (∫ x in a..b, f x) + (∫ x in b..1, f x) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals h0b hb1,
      ← intervalIntegral.integral_add_adjacent_intervals h0a hab_int]
  have hI1 : 0 ≤ ∫ x in (0 : ℝ)..a, f x := by
    refine intervalIntegral.integral_nonneg_of_ae_restrict ha ?_
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact hnonneg x ⟨hx.1, lt_of_lt_of_le hx.2 (le_trans (le_of_lt hab) hb)⟩
  have hI3 : 0 ≤ ∫ x in b..1, f x := by
    refine intervalIntegral.integral_nonneg_of_ae_restrict hb ?_
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact hnonneg x ⟨lt_of_le_of_lt (le_trans ha (le_of_lt hab)) hx.1, hx.2⟩
  have hI2 : 0 < ∫ x in a..b, f x := by
    obtain ⟨c, hc_mem, hc_min⟩ :=
      isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr (le_of_lt hab)) hcont
    have hfc : 0 < f c := hpos c hc_mem
    have hle : (∫ _ in a..b, f c) ≤ ∫ x in a..b, f x := by
      refine intervalIntegral.integral_mono_on (le_of_lt hab)
        intervalIntegrable_const hab_int fun x hx => hc_min hx
    rw [intervalIntegral.integral_const, smul_eq_mul] at hle
    exact lt_of_lt_of_le (mul_pos (sub_pos.mpr hab) hfc) hle
  linarith

/-- Source: kimura_maruyama_crow1963. -/
theorem wrightPartition_pos {θ₁ θ₂ : ℝ} (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂) (S : ℝ) :
    0 < wrightPartition θ₁ θ₂ S := by
  refine intervalIntegral_pos_of_nonneg_of_pos_on_sub (a := 1 / 4) (b := 3 / 4)
    (by norm_num) (by norm_num) (by norm_num)
    (wrightDensity_intervalIntegrable hθ₁ hθ₂ S)
    (fun x hx => wrightDensity_nonneg (le_of_lt hx.1) (le_of_lt hx.2)) ?_ ?_
  · refine continuousOn_of_forall_continuousAt fun x hx => ?_
    unfold wrightDensity
    exact (((ContinuousAt.rpow continuousAt_id continuousAt_const
      (Or.inl (by dsimp; linarith [hx.1]))).mul
      (ContinuousAt.rpow (by fun_prop) continuousAt_const
        (Or.inl (by linarith [hx.2])))).mul (by fun_prop))
  · exact fun x hx => wrightDensity_pos (by linarith [hx.1]) (by linarith [hx.2])

/-- Source: kimura_maruyama_crow1963. -/
theorem wrightFirstMoment_pos {θ₁ θ₂ : ℝ} (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂) (S : ℝ) :
    0 < wrightFirstMoment θ₁ θ₂ S := by
  refine intervalIntegral_pos_of_nonneg_of_pos_on_sub (a := 1 / 4) (b := 3 / 4)
    (by norm_num) (by norm_num) (by norm_num)
    (wrightFirstMoment_intervalIntegrable hθ₁ hθ₂ S)
    (fun x hx => mul_nonneg (le_of_lt hx.1) (wrightDensity_nonneg (le_of_lt hx.1) (le_of_lt hx.2)))
    ?_ ?_
  · refine continuousOn_of_forall_continuousAt fun x hx => ?_
    unfold wrightDensity
    exact continuousAt_id.mul (((ContinuousAt.rpow continuousAt_id continuousAt_const
      (Or.inl (by dsimp; linarith [hx.1]))).mul
      (ContinuousAt.rpow (by fun_prop) continuousAt_const
        (Or.inl (by linarith [hx.2])))).mul (by fun_prop))
  · exact fun x hx => mul_pos (by linarith [hx.1])
      (wrightDensity_pos (by linarith [hx.1]) (by linarith [hx.2]))

/-- Source: kimura_maruyama_crow1963. -/
theorem wrightFirstMoment_lt_wrightPartition {θ₁ θ₂ : ℝ} (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂) (S : ℝ) :
    wrightFirstMoment θ₁ θ₂ S < wrightPartition θ₁ θ₂ S := by
  have hsub : 0 < ∫ x in (0 : ℝ)..1, (1 - x) * wrightDensity θ₁ θ₂ S x := by
    have hint : IntervalIntegrable (fun x => (1 - x) * wrightDensity θ₁ θ₂ S x) volume 0 1 := by
      have h := (wrightDensity_intervalIntegrable hθ₁ hθ₂ S).sub
        (wrightFirstMoment_intervalIntegrable hθ₁ hθ₂ S)
      exact h.congr_ae (Filter.Eventually.of_forall fun x => by ring)
    refine intervalIntegral_pos_of_nonneg_of_pos_on_sub (a := 1 / 4) (b := 3 / 4)
      (by norm_num) (by norm_num) (by norm_num) hint
      (fun x hx => mul_nonneg (by linarith [hx.2])
        (wrightDensity_nonneg (le_of_lt hx.1) (le_of_lt hx.2))) ?_ ?_
    · refine continuousOn_of_forall_continuousAt fun x hx => ?_
      unfold wrightDensity
      exact (continuousAt_const.sub continuousAt_id).mul
        (((ContinuousAt.rpow continuousAt_id continuousAt_const
          (Or.inl (by dsimp; linarith [hx.1]))).mul
          (ContinuousAt.rpow (by fun_prop) continuousAt_const
            (Or.inl (by linarith [hx.2])))).mul (by fun_prop))
    · exact fun x hx => mul_pos (by linarith [hx.2])
        (wrightDensity_pos (by linarith [hx.1]) (by linarith [hx.2]))
  have heq : (∫ x in (0 : ℝ)..1, (1 - x) * wrightDensity θ₁ θ₂ S x) =
      wrightPartition θ₁ θ₂ S - wrightFirstMoment θ₁ θ₂ S := by
    unfold wrightPartition wrightFirstMoment
    rw [← intervalIntegral.integral_sub (wrightDensity_intervalIntegrable hθ₁ hθ₂ S)
      (wrightFirstMoment_intervalIntegrable hθ₁ hθ₂ S)]
    refine intervalIntegral.integral_congr fun x _ => by ring
  linarith

/-- Source: kimura_maruyama_crow1963. -/
theorem driftLoad_pos {θ₁ θ₂ : ℝ} (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂) (S : ℝ) {s : ℝ} (hs : 0 < s) :
    0 < driftLoad θ₁ θ₂ S s :=
  mul_pos hs (div_pos (wrightFirstMoment_pos hθ₁ hθ₂ S) (wrightPartition_pos hθ₁ hθ₂ S))

/-- Source: kimura_maruyama_crow1963. -/
theorem driftLoad_lt_sel {θ₁ θ₂ : ℝ} (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂) (S : ℝ) {s : ℝ} (hs : 0 < s) :
    driftLoad θ₁ θ₂ S s < s := by
  unfold driftLoad
  have hlt : wrightFirstMoment θ₁ θ₂ S / wrightPartition θ₁ θ₂ S < 1 :=
    (div_lt_one (wrightPartition_pos hθ₁ hθ₂ S)).mpr
      (wrightFirstMoment_lt_wrightPartition hθ₁ hθ₂ S)
  nlinarith

/-- Source: kimura_maruyama_crow1963. -/
theorem driftLoad_strictAnti_in_S {θ₁ θ₂ : ℝ} (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂)
    {s S₁ S₂ : ℝ} (hs : 0 < s) (hS : S₁ < S₂) :
    driftLoad θ₁ θ₂ S₂ s < driftLoad θ₁ θ₂ S₁ s := by
  set m : ℝ := wrightFirstMoment θ₁ θ₂ S₁ / wrightPartition θ₁ θ₂ S₁
  set Δ : ℝ := S₂ - S₁
  have hΔ : 0 < Δ := sub_pos.mpr hS
  have hZ₁ : 0 < wrightPartition θ₁ θ₂ S₁ := wrightPartition_pos hθ₁ hθ₂ S₁
  have hZ₂ : 0 < wrightPartition θ₁ θ₂ S₂ := wrightPartition_pos hθ₁ hθ₂ S₂
  have hm0 : 0 < m := div_pos (wrightFirstMoment_pos hθ₁ hθ₂ S₁) hZ₁
  have hm1 : m < 1 := (div_lt_one hZ₁).mpr (wrightFirstMoment_lt_wrightPartition hθ₁ hθ₂ S₁)
  let g : ℝ → ℝ := fun x =>
    (m - x) * (Real.exp (-Δ * x) - Real.exp (-Δ * m)) * wrightDensity θ₁ θ₂ S₁ x
  have hg_int : IntervalIntegrable g volume 0 1 := by
    have h1 := (wrightFirstMoment_intervalIntegrable hθ₁ hθ₂ S₂).const_mul (-1 : ℝ)
    have h2 := (wrightDensity_intervalIntegrable hθ₁ hθ₂ S₂).const_mul m
    have h3 := (wrightFirstMoment_intervalIntegrable hθ₁ hθ₂ S₁).const_mul (Real.exp (-Δ * m))
    have h4 := (wrightDensity_intervalIntegrable hθ₁ hθ₂ S₁).const_mul (-m * Real.exp (-Δ * m))
    have hsum := ((h2.add h1).add h3).add h4
    refine hsum.congr_ae (Filter.Eventually.of_forall fun x => ?_)
    dsimp only [g, wrightDensity]
    have hexp : Real.exp (-S₂ * x) = Real.exp (-Δ * x) * Real.exp (-S₁ * x) := by
      rw [← Real.exp_add]
      congr 1
      dsimp only [Δ]
      ring
    rw [hexp]
    ring
  have hg_nonneg : ∀ x ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ g x := fun x hx => by
    have hw : 0 ≤ wrightDensity θ₁ θ₂ S₁ x :=
      wrightDensity_nonneg (le_of_lt hx.1) (le_of_lt hx.2)
    have hprod : 0 ≤ (m - x) * (Real.exp (-Δ * x) - Real.exp (-Δ * m)) := by
      rcases le_total x m with hxm | hmx
      · exact mul_nonneg (sub_nonneg.mpr hxm)
          (sub_nonneg.mpr (Real.exp_le_exp.mpr (by nlinarith)))
      · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hmx)
          (sub_nonpos.mpr (Real.exp_le_exp.mpr (by nlinarith)))
    exact mul_nonneg hprod hw
  have hg_pos_of_ne : ∀ x ∈ Set.Ioo (0 : ℝ) 1, x ≠ m → 0 < g x := fun x hx hne => by
    have hw : 0 < wrightDensity θ₁ θ₂ S₁ x := wrightDensity_pos hx.1 hx.2
    have hprod : 0 < (m - x) * (Real.exp (-Δ * x) - Real.exp (-Δ * m)) := by
      rcases lt_or_gt_of_ne hne with hxm | hmx
      · exact mul_pos (sub_pos.mpr hxm)
          (sub_pos.mpr (Real.exp_lt_exp.mpr (by nlinarith)))
      · exact mul_pos_of_neg_of_neg (sub_neg.mpr hmx)
          (sub_neg.mpr (Real.exp_lt_exp.mpr (by nlinarith)))
    exact mul_pos hprod hw
  have hg_cont : ∀ {a b : ℝ}, 0 < a → b < 1 → ContinuousOn g (Set.Icc a b) := fun ha hb => by
    refine continuousOn_of_forall_continuousAt fun x hx => ?_
    dsimp only [g, wrightDensity]
    refine ((continuousAt_const.sub continuousAt_id).mul
      ((Real.continuous_exp.continuousAt.comp (continuousAt_const.mul continuousAt_id)).sub
        continuousAt_const)).mul ?_
    exact ((ContinuousAt.rpow continuousAt_id continuousAt_const
      (Or.inl (by dsimp; linarith [hx.1]))).mul
      (ContinuousAt.rpow (by fun_prop) continuousAt_const
        (Or.inl (by linarith [hx.2])))).mul (by fun_prop)
  have hg_int_pos : 0 < ∫ x in (0 : ℝ)..1, g x := by
    refine intervalIntegral_pos_of_nonneg_of_pos_on_sub (a := m / 4) (b := m / 2)
      (by linarith) (by linarith) (by linarith) hg_int hg_nonneg
      (hg_cont (by linarith) (by linarith)) ?_
    intro x hx
    exact hg_pos_of_ne x ⟨by linarith [hx.1], by linarith [hx.2]⟩ (by linarith [hx.2])
  have hg_eval : (∫ x in (0 : ℝ)..1, g x) =
      m * wrightPartition θ₁ θ₂ S₂ - wrightFirstMoment θ₁ θ₂ S₂ := by
    have hsplit : ∀ x : ℝ, g x =
        (m * wrightDensity θ₁ θ₂ S₂ x - x * wrightDensity θ₁ θ₂ S₂ x) -
        Real.exp (-Δ * m) * (m * wrightDensity θ₁ θ₂ S₁ x - x * wrightDensity θ₁ θ₂ S₁ x) := by
      intro x
      dsimp only [g, wrightDensity]
      have hexp : Real.exp (-S₂ * x) = Real.exp (-Δ * x) * Real.exp (-S₁ * x) := by
        rw [← Real.exp_add]
        congr 1
        dsimp only [Δ]
        ring
      rw [hexp]
      ring
    simp_rw [hsplit]
    have hA : IntervalIntegrable (fun x =>
        m * wrightDensity θ₁ θ₂ S₂ x - x * wrightDensity θ₁ θ₂ S₂ x) volume 0 1 :=
      ((wrightDensity_intervalIntegrable hθ₁ hθ₂ S₂).const_mul m).sub
        (wrightFirstMoment_intervalIntegrable hθ₁ hθ₂ S₂)
    have hB : IntervalIntegrable (fun x =>
        m * wrightDensity θ₁ θ₂ S₁ x - x * wrightDensity θ₁ θ₂ S₁ x) volume 0 1 :=
      ((wrightDensity_intervalIntegrable hθ₁ hθ₂ S₁).const_mul m).sub
        (wrightFirstMoment_intervalIntegrable hθ₁ hθ₂ S₁)
    rw [intervalIntegral.integral_sub hA (hB.const_mul _),
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub ((wrightDensity_intervalIntegrable hθ₁ hθ₂ S₂).const_mul m)
        (wrightFirstMoment_intervalIntegrable hθ₁ hθ₂ S₂),
      intervalIntegral.integral_sub ((wrightDensity_intervalIntegrable hθ₁ hθ₂ S₁).const_mul m)
        (wrightFirstMoment_intervalIntegrable hθ₁ hθ₂ S₁),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    change (m * wrightPartition θ₁ θ₂ S₂ - wrightFirstMoment θ₁ θ₂ S₂) -
      Real.exp (-Δ * m) * (m * wrightPartition θ₁ θ₂ S₁ - wrightFirstMoment θ₁ θ₂ S₁) = _
    have hcancel : m * wrightPartition θ₁ θ₂ S₁ - wrightFirstMoment θ₁ θ₂ S₁ = 0 := by
      dsimp only [m]
      rw [div_mul_cancel₀ _ (ne_of_gt hZ₁), sub_self]
    rw [hcancel, mul_zero, sub_zero]
  have hlt : wrightFirstMoment θ₁ θ₂ S₂ / wrightPartition θ₁ θ₂ S₂ < m := by
    rw [div_lt_iff₀ hZ₂]
    linarith
  unfold driftLoad
  exact mul_lt_mul_of_pos_left hlt hs

/-- Source: kimura_maruyama_crow1963. -/
theorem wrightFirstMoment_div_wrightPartition_zero {θ₁ θ₂ : ℝ} (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂) :
    wrightFirstMoment θ₁ θ₂ 0 / wrightPartition θ₁ θ₂ 0 = θ₁ / (θ₁ + θ₂) := by
  have hcpow_eq : ∀ {a b : ℝ},
      ((∫ x in (0 : ℝ)..1, x ^ (a - 1) * (1 - x) ^ (b - 1) : ℝ) : ℂ) =
        Complex.betaIntegral (a : ℂ) (b : ℂ) := by
    intro a b
    rw [← intervalIntegral.integral_ofReal, Complex.betaIntegral]
    refine intervalIntegral.integral_congr_ae ?_
    have hIoo : ∀ᵐ x ∂volume, x ∈ Set.uIoc (0 : ℝ) 1 → x ∈ Set.Ioo (0 : ℝ) 1 := by
      rw [Set.uIoc_of_le (by norm_num)]
      have hne : ∀ᵐ x ∂volume, x ≠ (1 : ℝ) := by
        rw [ae_iff]
        simp
      filter_upwards [hne] with x hx hmem
      exact ⟨hmem.1, lt_of_le_of_ne hmem.2 hx⟩
    filter_upwards [hIoo] with x hx hmem
    have h01 := hx hmem
    push_cast
    rw [Complex.ofReal_cpow (le_of_lt h01.1), Complex.ofReal_cpow (le_of_lt (sub_pos.mpr h01.2))]
    push_cast
    rfl
  have hZ0 : ((wrightPartition θ₁ θ₂ 0 : ℝ) : ℂ) = Complex.betaIntegral (θ₁ : ℂ) (θ₂ : ℂ) := by
    have heq : wrightPartition θ₁ θ₂ 0 = ∫ x in (0 : ℝ)..1, x ^ (θ₁ - 1) * (1 - x) ^ (θ₂ - 1) := by
      unfold wrightPartition wrightDensity
      refine intervalIntegral.integral_congr fun x _ => by simp
    rw [heq, hcpow_eq]
  have hM0 : ((wrightFirstMoment θ₁ θ₂ 0 : ℝ) : ℂ) =
      Complex.betaIntegral ((θ₁ + 1 : ℝ) : ℂ) (θ₂ : ℂ) := by
    have heq : wrightFirstMoment θ₁ θ₂ 0 =
        ∫ x in (0 : ℝ)..1, x ^ ((θ₁ + 1) - 1) * (1 - x) ^ (θ₂ - 1) := by
      unfold wrightFirstMoment wrightDensity
      refine intervalIntegral.integral_congr_ae ?_
      have hne : ∀ᵐ x ∂volume, x ≠ (0 : ℝ) := by rw [ae_iff]; simp
      filter_upwards [hne] with x hx hmem
      rw [Set.uIoc_of_le (by norm_num)] at hmem
      have hx0 : 0 < x := hmem.1
      simp only [neg_zero, zero_mul, Real.exp_zero, mul_one, add_sub_cancel_right]
      calc
        x * (x ^ (θ₁ - 1) * (1 - x) ^ (θ₂ - 1)) =
            (x ^ (1 : ℝ) * x ^ (θ₁ - 1)) * (1 - x) ^ (θ₂ - 1) := by
          rw [Real.rpow_one]; ring
        _ = x ^ (1 + (θ₁ - 1)) * (1 - x) ^ (θ₂ - 1) := by rw [← Real.rpow_add hx0]
        _ = x ^ θ₁ * (1 - x) ^ (θ₂ - 1) := by congr 2; ring
    rw [heq, hcpow_eq]
  have hRem : ((wrightPartition θ₁ θ₂ 0 - wrightFirstMoment θ₁ θ₂ 0 : ℝ) : ℂ) =
      Complex.betaIntegral (θ₁ : ℂ) ((θ₂ + 1 : ℝ) : ℂ) := by
    have heq : wrightPartition θ₁ θ₂ 0 - wrightFirstMoment θ₁ θ₂ 0 =
        ∫ x in (0 : ℝ)..1, x ^ (θ₁ - 1) * (1 - x) ^ ((θ₂ + 1) - 1) := by
      unfold wrightPartition wrightFirstMoment
      rw [← intervalIntegral.integral_sub (wrightDensity_intervalIntegrable hθ₁ hθ₂ 0)
        (wrightFirstMoment_intervalIntegrable hθ₁ hθ₂ 0)]
      refine intervalIntegral.integral_congr_ae ?_
      have hne : ∀ᵐ x ∂volume, x ≠ (1 : ℝ) := by rw [ae_iff]; simp
      filter_upwards [hne] with x hx hmem
      rw [Set.uIoc_of_le (by norm_num)] at hmem
      have hx1 : 0 < 1 - x := sub_pos.mpr (lt_of_le_of_ne hmem.2 hx)
      unfold wrightDensity
      simp only [neg_zero, zero_mul, Real.exp_zero, mul_one, add_sub_cancel_right]
      calc
        x ^ (θ₁ - 1) * (1 - x) ^ (θ₂ - 1) - x * (x ^ (θ₁ - 1) * (1 - x) ^ (θ₂ - 1))
          = x ^ (θ₁ - 1) * ((1 - x) ^ (1 : ℝ) * (1 - x) ^ (θ₂ - 1)) := by
            rw [Real.rpow_one]; ring
        _ = x ^ (θ₁ - 1) * (1 - x) ^ (1 + (θ₂ - 1)) := by rw [← Real.rpow_add hx1]
        _ = x ^ (θ₁ - 1) * (1 - x) ^ θ₂ := by congr 2; ring
    rw [heq, hcpow_eq]
  have hrec := Complex.betaIntegral_recurrence (u := (θ₁ : ℂ)) (v := (θ₂ : ℂ))
    (by simp [hθ₁]) (by simp [hθ₂])
  have hrec_cast :
      (θ₁ : ℂ) * ((wrightPartition θ₁ θ₂ 0 - wrightFirstMoment θ₁ θ₂ 0 : ℝ) : ℂ) =
        (θ₂ : ℂ) * ((wrightFirstMoment θ₁ θ₂ 0 : ℝ) : ℂ) := by
    rw [hRem, hM0]
    simpa [Complex.ofReal_add, Complex.ofReal_one] using hrec
  have hreal : θ₁ * (wrightPartition θ₁ θ₂ 0 - wrightFirstMoment θ₁ θ₂ 0) =
      θ₂ * wrightFirstMoment θ₁ θ₂ 0 := by
    exact_mod_cast hrec_cast
  have hZpos : wrightPartition θ₁ θ₂ 0 ≠ 0 := ne_of_gt (wrightPartition_pos hθ₁ hθ₂ 0)
  have hsum : θ₁ + θ₂ ≠ 0 := ne_of_gt (add_pos hθ₁ hθ₂)
  rw [div_eq_div_iff hZpos hsum]
  linarith

/-- Source: kimura_maruyama_crow1963. -/
theorem driftLoad_tendsto_small_Ne {θ₁ θ₂ : ℝ} (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂) (s : ℝ) :
    Tendsto (fun S => driftLoad θ₁ θ₂ S s) (𝓝 0) (𝓝 (s * (θ₁ / (θ₁ + θ₂)))) := by
  have hZ0 : 0 < wrightPartition θ₁ θ₂ 0 := wrightPartition_pos hθ₁ hθ₂ 0
  have hM0 : 0 < wrightFirstMoment θ₁ θ₂ 0 := wrightFirstMoment_pos hθ₁ hθ₂ 0
  have hratio_lo : ∀ S : ℝ,
      Real.exp (-2 * |S|) * (θ₁ / (θ₁ + θ₂)) ≤
        wrightFirstMoment θ₁ θ₂ S / wrightPartition θ₁ θ₂ S := fun S => by
    rw [← wrightFirstMoment_div_wrightPartition_zero hθ₁ hθ₂]
    have hMlo : Real.exp (-|S|) * wrightFirstMoment θ₁ θ₂ 0 ≤ wrightFirstMoment θ₁ θ₂ S := by
      unfold wrightFirstMoment
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on (by norm_num)
        ((wrightFirstMoment_intervalIntegrable hθ₁ hθ₂ 0).const_mul _)
        (wrightFirstMoment_intervalIntegrable hθ₁ hθ₂ S) fun x hx => ?_
      unfold wrightDensity
      simp only [neg_zero, zero_mul, Real.exp_zero, mul_one]
      have hexp : Real.exp (-|S|) ≤ Real.exp (-S * x) := by
        refine Real.exp_le_exp.mpr ?_
        have h1 : -|S| ≤ -S := neg_le_neg (le_abs_self S)
        have h2 : -|S| ≤ S := by linarith [neg_abs_le S]
        nlinarith [hx.1, hx.2, abs_nonneg S]
      have hbase : 0 ≤ x * (x ^ (θ₁ - 1) * (1 - x) ^ (θ₂ - 1)) :=
        mul_nonneg hx.1 (mul_nonneg (Real.rpow_nonneg hx.1 _)
          (Real.rpow_nonneg (sub_nonneg.mpr hx.2) _))
      calc
        Real.exp (-|S|) * (x * (x ^ (θ₁ - 1) * (1 - x) ^ (θ₂ - 1)))
          = x * (x ^ (θ₁ - 1) * (1 - x) ^ (θ₂ - 1)) * Real.exp (-|S|) := by ring
        _ ≤ x * (x ^ (θ₁ - 1) * (1 - x) ^ (θ₂ - 1)) * Real.exp (-S * x) :=
          mul_le_mul_of_nonneg_left hexp hbase
        _ = x * (x ^ (θ₁ - 1) * (1 - x) ^ (θ₂ - 1) * Real.exp (-S * x)) := by ring
    have hZhi : wrightPartition θ₁ θ₂ S ≤ Real.exp |S| * wrightPartition θ₁ θ₂ 0 := by
      unfold wrightPartition
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on (by norm_num)
        (wrightDensity_intervalIntegrable hθ₁ hθ₂ S)
        ((wrightDensity_intervalIntegrable hθ₁ hθ₂ 0).const_mul _) fun x hx => ?_
      unfold wrightDensity
      simp only [neg_zero, zero_mul, Real.exp_zero, mul_one]
      have hexp : Real.exp (-S * x) ≤ Real.exp |S| := by
        refine Real.exp_le_exp.mpr ?_
        have h1 : -S ≤ |S| := neg_le_abs S
        nlinarith [hx.1, hx.2, abs_nonneg S]
      have hbase : 0 ≤ x ^ (θ₁ - 1) * (1 - x) ^ (θ₂ - 1) :=
        mul_nonneg (Real.rpow_nonneg hx.1 _) (Real.rpow_nonneg (sub_nonneg.mpr hx.2) _)
      calc
        x ^ (θ₁ - 1) * (1 - x) ^ (θ₂ - 1) * Real.exp (-S * x)
          ≤ x ^ (θ₁ - 1) * (1 - x) ^ (θ₂ - 1) * Real.exp |S| :=
            mul_le_mul_of_nonneg_left hexp hbase
        _ = Real.exp |S| * (x ^ (θ₁ - 1) * (1 - x) ^ (θ₂ - 1)) := by ring
    have hZpos := wrightPartition_pos hθ₁ hθ₂ S
    have h1 : Real.exp (-|S|) * wrightFirstMoment θ₁ θ₂ 0 /
        (Real.exp |S| * wrightPartition θ₁ θ₂ 0) ≤
        wrightFirstMoment θ₁ θ₂ S / wrightPartition θ₁ θ₂ S := by
      rw [div_le_div_iff₀ (mul_pos (Real.exp_pos _) hZ0) hZpos]
      calc
        Real.exp (-|S|) * wrightFirstMoment θ₁ θ₂ 0 * wrightPartition θ₁ θ₂ S
          ≤ wrightFirstMoment θ₁ θ₂ S * wrightPartition θ₁ θ₂ S :=
            mul_le_mul_of_nonneg_right hMlo (le_of_lt hZpos)
        _ ≤ wrightFirstMoment θ₁ θ₂ S * (Real.exp |S| * wrightPartition θ₁ θ₂ 0) :=
            mul_le_mul_of_nonneg_left hZhi (le_of_lt (wrightFirstMoment_pos hθ₁ hθ₂ S))
    have h2 : Real.exp (-2 * |S|) * (wrightFirstMoment θ₁ θ₂ 0 / wrightPartition θ₁ θ₂ 0) =
        Real.exp (-|S|) * wrightFirstMoment θ₁ θ₂ 0 / (Real.exp |S| * wrightPartition θ₁ θ₂ 0) := by
      rw [show (-2 * |S| : ℝ) = -|S| - |S| by ring, Real.exp_sub]
      field_simp [ne_of_gt (Real.exp_pos |S|), ne_of_gt hZ0]
    linarith
  have hratio_hi : ∀ S : ℝ,
      wrightFirstMoment θ₁ θ₂ S / wrightPartition θ₁ θ₂ S ≤
        Real.exp (2 * |S|) * (θ₁ / (θ₁ + θ₂)) := fun S => by
    rw [← wrightFirstMoment_div_wrightPartition_zero hθ₁ hθ₂]
    have hMhi : wrightFirstMoment θ₁ θ₂ S ≤ Real.exp |S| * wrightFirstMoment θ₁ θ₂ 0 := by
      unfold wrightFirstMoment
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on (by norm_num)
        (wrightFirstMoment_intervalIntegrable hθ₁ hθ₂ S)
        ((wrightFirstMoment_intervalIntegrable hθ₁ hθ₂ 0).const_mul _) fun x hx => ?_
      unfold wrightDensity
      simp only [neg_zero, zero_mul, Real.exp_zero, mul_one]
      have hexp : Real.exp (-S * x) ≤ Real.exp |S| := by
        refine Real.exp_le_exp.mpr ?_
        have h1 : -S ≤ |S| := neg_le_abs S
        nlinarith [hx.1, hx.2, abs_nonneg S]
      have hbase : 0 ≤ x * (x ^ (θ₁ - 1) * (1 - x) ^ (θ₂ - 1)) :=
        mul_nonneg hx.1 (mul_nonneg (Real.rpow_nonneg hx.1 _)
          (Real.rpow_nonneg (sub_nonneg.mpr hx.2) _))
      calc
        x * (x ^ (θ₁ - 1) * (1 - x) ^ (θ₂ - 1) * Real.exp (-S * x))
          = x * (x ^ (θ₁ - 1) * (1 - x) ^ (θ₂ - 1)) * Real.exp (-S * x) := by ring
        _ ≤ x * (x ^ (θ₁ - 1) * (1 - x) ^ (θ₂ - 1)) * Real.exp |S| :=
          mul_le_mul_of_nonneg_left hexp hbase
        _ = Real.exp |S| * (x * (x ^ (θ₁ - 1) * (1 - x) ^ (θ₂ - 1))) := by ring
    have hZlo : Real.exp (-|S|) * wrightPartition θ₁ θ₂ 0 ≤ wrightPartition θ₁ θ₂ S := by
      unfold wrightPartition
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on (by norm_num)
        ((wrightDensity_intervalIntegrable hθ₁ hθ₂ 0).const_mul _)
        (wrightDensity_intervalIntegrable hθ₁ hθ₂ S) fun x hx => ?_
      unfold wrightDensity
      simp only [neg_zero, zero_mul, Real.exp_zero, mul_one]
      have hexp : Real.exp (-|S|) ≤ Real.exp (-S * x) := by
        refine Real.exp_le_exp.mpr ?_
        have h1 : -|S| ≤ -S := neg_le_neg (le_abs_self S)
        nlinarith [hx.1, hx.2, abs_nonneg S]
      have hbase : 0 ≤ x ^ (θ₁ - 1) * (1 - x) ^ (θ₂ - 1) :=
        mul_nonneg (Real.rpow_nonneg hx.1 _) (Real.rpow_nonneg (sub_nonneg.mpr hx.2) _)
      calc
        Real.exp (-|S|) * (x ^ (θ₁ - 1) * (1 - x) ^ (θ₂ - 1))
          = x ^ (θ₁ - 1) * (1 - x) ^ (θ₂ - 1) * Real.exp (-|S|) := by ring
        _ ≤ x ^ (θ₁ - 1) * (1 - x) ^ (θ₂ - 1) * Real.exp (-S * x) :=
          mul_le_mul_of_nonneg_left hexp hbase
    have hZpos := wrightPartition_pos hθ₁ hθ₂ S
    have h1 : wrightFirstMoment θ₁ θ₂ S / wrightPartition θ₁ θ₂ S ≤
        Real.exp |S| * wrightFirstMoment θ₁ θ₂ 0 / (Real.exp (-|S|) * wrightPartition θ₁ θ₂ 0) := by
      rw [div_le_div_iff₀ hZpos (mul_pos (Real.exp_pos _) hZ0)]
      calc
        wrightFirstMoment θ₁ θ₂ S * (Real.exp (-|S|) * wrightPartition θ₁ θ₂ 0)
          ≤ Real.exp |S| * wrightFirstMoment θ₁ θ₂ 0 *
              (Real.exp (-|S|) * wrightPartition θ₁ θ₂ 0) :=
            mul_le_mul_of_nonneg_right hMhi (mul_nonneg (le_of_lt (Real.exp_pos _)) (le_of_lt hZ0))
        _ ≤ Real.exp |S| * wrightFirstMoment θ₁ θ₂ 0 * wrightPartition θ₁ θ₂ S :=
            mul_le_mul_of_nonneg_left hZlo (mul_nonneg (le_of_lt (Real.exp_pos _)) (le_of_lt hM0))
    have h2 : Real.exp (2 * |S|) * (wrightFirstMoment θ₁ θ₂ 0 / wrightPartition θ₁ θ₂ 0) =
        Real.exp |S| * wrightFirstMoment θ₁ θ₂ 0 / (Real.exp (-|S|) * wrightPartition θ₁ θ₂ 0) := by
      rw [show (2 * |S| : ℝ) = |S| - (-|S|) by ring, Real.exp_sub]
      field_simp [ne_of_gt (Real.exp_pos (-|S|)), ne_of_gt hZ0]
    linarith
  have hlo : Tendsto (fun S : ℝ => Real.exp (-2 * |S|) * (θ₁ / (θ₁ + θ₂))) (𝓝 0)
      (𝓝 (θ₁ / (θ₁ + θ₂))) := by
    have hcont : Continuous (fun S : ℝ => Real.exp (-2 * |S|) * (θ₁ / (θ₁ + θ₂))) := by fun_prop
    simpa using (hcont.continuousAt (x := (0 : ℝ))).tendsto
  have hhi : Tendsto (fun S : ℝ => Real.exp (2 * |S|) * (θ₁ / (θ₁ + θ₂))) (𝓝 0)
      (𝓝 (θ₁ / (θ₁ + θ₂))) := by
    have hcont : Continuous (fun S : ℝ => Real.exp (2 * |S|) * (θ₁ / (θ₁ + θ₂))) := by fun_prop
    simpa using (hcont.continuousAt (x := (0 : ℝ))).tendsto
  have hratio : Tendsto (fun S => wrightFirstMoment θ₁ θ₂ S / wrightPartition θ₁ θ₂ S)
      (𝓝 0) (𝓝 (θ₁ / (θ₁ + θ₂))) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le hlo hhi hratio_lo hratio_hi
  exact hratio.const_mul s

/-- Source: kimura_maruyama_crow1963. -/
theorem driftLoad_exceeds_haldane_muller_small_Ne {θ₁ θ₂ s μ : ℝ}
    (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂) (hgt : μ < s * (θ₁ / (θ₁ + θ₂))) :
    ∃ S₀ > 0, ∀ S ∈ Set.Icc (0 : ℝ) S₀, μ < driftLoad θ₁ θ₂ S s := by
  have ht := driftLoad_tendsto_small_Ne hθ₁ hθ₂ s
  have hev : ∀ᶠ S in 𝓝 (0 : ℝ), μ < driftLoad θ₁ θ₂ S s :=
    ht.eventually (Ioi_mem_nhds hgt)
  rw [Metric.eventually_nhds_iff] at hev
  rcases hev with ⟨ε, hε, hball⟩
  refine ⟨ε / 2, by linarith, fun S hS => hball ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hS.1]
  linarith [hS.2]

/-- Source: crow_kimura1970, ch. 6; crow1958_load. -/
def inbredMeanFitness (s h p F : ℝ) : ℝ :=
  ((1 - p) ^ 2 + F * p * (1 - p)) * 1 +
    (2 * p * (1 - p) * (1 - F)) * (1 - h * s) +
    (p ^ 2 + F * p * (1 - p)) * (1 - s)

/-- Source: crow_kimura1970, ch. 6; crow1958_load. -/
def inbredLoad (s h p F : ℝ) : ℝ :=
  1 - inbredMeanFitness s h p F

/-- Source: crow_kimura1970, ch. 6; crow1958_load. -/
def inbreedingLoadSlope (s h p : ℝ) : ℝ :=
  s * (1 - 2 * h) * p * (1 - p)

/-- Source: crow_kimura1970, ch. 6; crow1958_load. -/
theorem inbredLoad_linear (s h p F : ℝ) :
    inbredLoad s h p F = inbredLoad s h p 0 + inbreedingLoadSlope s h p * F := by
  unfold inbredLoad inbredMeanFitness inbreedingLoadSlope
  ring

/-- Source: crow_kimura1970, ch. 6; crow1958_load. -/
theorem inbreedingLoadSlope_pos {s h p : ℝ} (hs : 0 < s) (hh : h < 1 / 2)
    (hp0 : 0 < p) (hp1 : p < 1) :
    0 < inbreedingLoadSlope s h p := by
  unfold inbreedingLoadSlope
  have h1 : 0 < 1 - 2 * h := by linarith
  have h2 : 0 < 1 - p := sub_pos.mpr hp1
  positivity

/-- Source: crow_kimura1970, ch. 6; crow1958_load. -/
theorem inbredLoad_strictMono_in_F {s h p F₁ F₂ : ℝ} (hs : 0 < s) (hh : h < 1 / 2)
    (hp0 : 0 < p) (hp1 : p < 1) (hF : F₁ < F₂) :
    inbredLoad s h p F₁ < inbredLoad s h p F₂ := by
  rw [inbredLoad_linear s h p F₁, inbredLoad_linear s h p F₂]
  have hB := inbreedingLoadSlope_pos hs hh hp0 hp1
  nlinarith

end DriftAndInbreedingLoad

section ContinuumVsHouseOfCards

/-- Source: kimura1965_continuum. -/
noncomputable def coaVarianceHaploid (V_M V_S : ℝ) : ℝ :=
  Real.sqrt (V_M * V_S)

/-- Source: kimura1965_continuum. -/
noncomputable def coaVarianceDiploid (V_M V_S : ℝ) : ℝ :=
  Real.sqrt (2 * V_M * V_S)

/-- Source: kimura1965_continuum. -/
noncomputable def coaVariance (V_M V_S : ℝ) : ℝ :=
  coaVarianceDiploid V_M V_S

/-- Source: kimura1965_continuum. -/
theorem coaVarianceDiploid_eq_sqrt_two_mul_haploid {V_M V_S : ℝ}
    (hVM : 0 ≤ V_M) (hVS : 0 ≤ V_S) :
    coaVarianceDiploid V_M V_S = Real.sqrt 2 * coaVarianceHaploid V_M V_S := by
  unfold coaVarianceDiploid coaVarianceHaploid
  rw [mul_assoc, Real.sqrt_mul' 2 (mul_nonneg hVM hVS)]

/-- Source: kimura1965_continuum. -/
theorem coa_haploid_continuous_balance_iff {V_G V_M V_S : ℝ}
    (hVM : 0 < V_M) (hVS : 0 < V_S) (hVG : 0 ≤ V_G) :
    V_G ^ 2 / V_S = V_M ↔ V_G = coaVarianceHaploid V_M V_S := by
  unfold coaVarianceHaploid
  have hVS0 : V_S ≠ 0 := ne_of_gt hVS
  have hprod : 0 ≤ V_M * V_S := by positivity
  constructor
  · intro h
    have hsq : V_G ^ 2 = V_M * V_S := (div_eq_iff hVS0).mp h
    rw [← Real.sqrt_sq hVG, hsq]
  · intro h
    rw [h, Real.sq_sqrt hprod]
    field_simp [hVS0]

/-- Source: kimura1965_continuum. -/
theorem coa_continuous_balance_iff {V_G V_M V_S : ℝ}
    (hVM : 0 < V_M) (hVS : 0 < V_S) (hVG : 0 ≤ V_G) :
    V_G ^ 2 / (2 * V_S) = V_M ↔ V_G = coaVariance V_M V_S := by
  unfold coaVariance coaVarianceDiploid
  have h2VS : (2 * V_S : ℝ) ≠ 0 := by positivity
  have hprod : 0 ≤ 2 * V_M * V_S := by positivity
  constructor
  · intro h
    have hsq : V_G ^ 2 = 2 * V_M * V_S := by
      have := (div_eq_iff h2VS).mp h
      linarith
    rw [← Real.sqrt_sq hVG, hsq]
  · intro h
    rw [h, Real.sq_sqrt hprod]
    field_simp

/-- Source: kimura1965_continuum. -/
noncomputable def coaStep (V_M V_S V : ℝ) : ℝ :=
  V * V_S / (V + V_S) + V_M

/-- Source: kimura1965_continuum. -/
noncomputable def coaDiscreteEq (V_M V_S : ℝ) : ℝ :=
  (V_M + Real.sqrt (V_M ^ 2 + 4 * V_M * V_S)) / 2

/-- Source: kimura1965_continuum. -/
theorem coaDiscreteEq_pos {V_M V_S : ℝ} (hVM : 0 < V_M) (hVS : 0 < V_S) :
    0 < coaDiscreteEq V_M V_S := by
  unfold coaDiscreteEq
  have hsq : 0 < Real.sqrt (V_M ^ 2 + 4 * V_M * V_S) :=
    Real.sqrt_pos.mpr (by positivity)
  linarith

/-- Source: kimura1965_continuum. -/
theorem coaStep_fixedPoint_iff {V_M V_S V : ℝ} (hVM : 0 < V_M) (hVS : 0 < V_S) (hV : 0 < V) :
    coaStep V_M V_S V = V ↔ V = coaDiscreteEq V_M V_S := by
  unfold coaStep coaDiscreteEq
  have hden : V + V_S ≠ 0 := ne_of_gt (add_pos hV hVS)
  have hdisc : 0 ≤ V_M ^ 2 + 4 * V_M * V_S := by positivity
  have hsqrt : Real.sqrt (V_M ^ 2 + 4 * V_M * V_S) ^ 2 = V_M ^ 2 + 4 * V_M * V_S :=
    Real.sq_sqrt hdisc
  have hsqrt_gt : V_M < Real.sqrt (V_M ^ 2 + 4 * V_M * V_S) := by
    have hlt : V_M ^ 2 < V_M ^ 2 + 4 * V_M * V_S := by nlinarith
    have h0 : 0 ≤ Real.sqrt (V_M ^ 2 + 4 * V_M * V_S) := Real.sqrt_nonneg _
    nlinarith
  constructor
  · intro h
    have hquad : V ^ 2 - V_M * V - V_M * V_S = 0 := by
      have h1 : V * V_S = (V - V_M) * (V + V_S) := by
        have := (div_eq_iff hden).mp (show V * V_S / (V + V_S) = V - V_M by linarith)
        linarith
      nlinarith
    have hcomp : (2 * V - V_M) ^ 2 = Real.sqrt (V_M ^ 2 + 4 * V_M * V_S) ^ 2 := by
      rw [hsqrt]
      nlinarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hcomp with hpos | hneg
    · linarith
    · linarith
  · intro h
    rw [h]
    set S := Real.sqrt (V_M ^ 2 + 4 * V_M * V_S)
    have hden' : (V_M + S) / 2 + V_S ≠ 0 := by linarith
    have hnum : (V_M + S) / 2 * V_S = ((V_M + S) / 2 - V_M) * ((V_M + S) / 2 + V_S) := by
      have hquad : S ^ 2 = V_M ^ 2 + 4 * V_M * V_S := hsqrt
      nlinarith
    have hdiv : (V_M + S) / 2 * V_S / ((V_M + S) / 2 + V_S) = (V_M + S) / 2 - V_M :=
      (div_eq_iff hden').mpr hnum
    linarith

/-- Source: kimura1965_continuum. -/
theorem coaStep_iterate_nonneg {V_M V_S V₀ : ℝ} (hVM : 0 < V_M) (hVS : 0 < V_S) (hV₀ : 0 ≤ V₀) :
    ∀ n : ℕ, 0 ≤ (coaStep V_M V_S)^[n] V₀ := by
  intro n
  induction n with
  | zero => exact hV₀
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    unfold coaStep
    have hden : 0 < (coaStep V_M V_S)^[k] V₀ + V_S := by linarith
    exact add_nonneg (div_nonneg (mul_nonneg ih (le_of_lt hVS)) (le_of_lt hden)) (le_of_lt hVM)

/-- Source: kimura1965_continuum. -/
theorem coaStep_contraction {V_M V_S V : ℝ} (hVM : 0 < V_M) (hVS : 0 < V_S) (hV : 0 ≤ V) :
    |coaStep V_M V_S V - coaDiscreteEq V_M V_S| ≤
      (V_S / (coaDiscreteEq V_M V_S + V_S)) * |V - coaDiscreteEq V_M V_S| := by
  set Vstar := coaDiscreteEq V_M V_S
  have hVs : 0 < Vstar := coaDiscreteEq_pos hVM hVS
  have hfix : coaStep V_M V_S Vstar = Vstar :=
    (coaStep_fixedPoint_iff hVM hVS hVs).mpr rfl
  have hden1 : 0 < V + V_S := by linarith
  have hden2 : 0 < Vstar + V_S := by linarith
  have hdiff : coaStep V_M V_S V - Vstar =
      (V_S / (V + V_S)) * (V_S / (Vstar + V_S)) * (V - Vstar) := by
    conv_lhs => rw [← hfix]
    unfold coaStep
    field_simp [ne_of_gt hden1, ne_of_gt hden2]
    ring
  rw [hdiff, abs_mul, abs_mul,
    abs_of_pos (div_pos hVS hden1), abs_of_pos (div_pos hVS hden2)]
  have hle1 : V_S / (V + V_S) ≤ 1 := (div_le_one hden1).mpr (by linarith)
  have hfac : 0 ≤ (V_S / (Vstar + V_S)) * |V - Vstar| :=
    mul_nonneg (le_of_lt (div_pos hVS hden2)) (abs_nonneg _)
  calc
    V_S / (V + V_S) * (V_S / (Vstar + V_S)) * |V - Vstar|
      = (V_S / (V + V_S)) * ((V_S / (Vstar + V_S)) * |V - Vstar|) := by ring
    _ ≤ 1 * ((V_S / (Vstar + V_S)) * |V - Vstar|) := mul_le_mul_of_nonneg_right hle1 hfac
    _ = (V_S / (Vstar + V_S)) * |V - Vstar| := one_mul _

/-- Source: kimura1965_continuum. -/
theorem coaStep_tendsto_eq {V_M V_S V₀ : ℝ} (hVM : 0 < V_M) (hVS : 0 < V_S) (hV₀ : 0 < V₀) :
    Tendsto (fun n : ℕ => (coaStep V_M V_S)^[n] V₀) atTop (𝓝 (coaDiscreteEq V_M V_S)) := by
  set Vstar := coaDiscreteEq V_M V_S
  set q : ℝ := V_S / (Vstar + V_S)
  have hVs : 0 < Vstar := coaDiscreteEq_pos hVM hVS
  have hq0 : 0 ≤ q := le_of_lt (div_pos hVS (by linarith))
  have hq1 : q < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hbound : ∀ n : ℕ, |(coaStep V_M V_S)^[n] V₀ - Vstar| ≤ q ^ n * |V₀ - Vstar| := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', pow_succ']
      calc
        |coaStep V_M V_S ((coaStep V_M V_S)^[k] V₀) - Vstar|
          ≤ q * |(coaStep V_M V_S)^[k] V₀ - Vstar| :=
            coaStep_contraction hVM hVS (coaStep_iterate_nonneg hVM hVS (le_of_lt hV₀) k)
        _ ≤ q * (q ^ k * |V₀ - Vstar|) := mul_le_mul_of_nonneg_left ih hq0
        _ = q * q ^ k * |V₀ - Vstar| := by ring
  rw [Metric.tendsto_atTop]
  have hpow : Tendsto (fun n : ℕ => q ^ n * |V₀ - Vstar|) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).mul_const |V₀ - Vstar|
  intro ε hε
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hpow) ε hε
  refine ⟨N, fun n hn => ?_⟩
  rw [Real.dist_eq]
  have h1 := hN n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (pow_nonneg hq0 n) (abs_nonneg _))] at h1
  exact lt_of_le_of_lt (hbound n) h1

/-- Source: turelli1984. -/
def hocVariance (U V_S : ℝ) : ℝ :=
  4 * U * V_S

/-- Source: kimura1965_continuum; turelli1984. -/
theorem hoc_lt_coa_iff {U V_M V_S : ℝ} (hU : 0 < U) (hVM : 0 < V_M) (hVS : 0 < V_S) :
    hocVariance U V_S < coaVariance V_M V_S ↔ 8 * U ^ 2 * V_S < V_M := by
  unfold hocVariance coaVariance coaVarianceDiploid
  have h1 : 0 ≤ 4 * U * V_S := by positivity
  have h2 : 0 ≤ 2 * V_M * V_S := by positivity
  rw [Real.lt_sqrt h1]
  constructor <;> intro h <;> nlinarith

/-- Source: kimura1965_continuum; turelli1984. -/
theorem hoc_lt_coa_effect_variance_iff {U α V_S : ℝ}
    (hU : 0 < U) (hα : α ≠ 0) (hVS : 0 < V_S) :
    hocVariance U V_S < coaVariance (2 * U * α ^ 2) V_S ↔ 4 * U * V_S < α ^ 2 := by
  have hα2 : 0 < α ^ 2 := sq_pos_of_ne_zero hα
  rw [hoc_lt_coa_iff hU (by positivity) hVS]
  constructor <;> intro h <;> nlinarith

/-- Source: kimura1965_continuum. -/
theorem coaDiscreteEq_bounds {V_M V_S : ℝ} (hVM : 0 < V_M) (hVS : 0 < V_S) :
    Real.sqrt (V_M * V_S) < coaDiscreteEq V_M V_S ∧
      coaDiscreteEq V_M V_S < Real.sqrt (V_M * V_S) + V_M := by
  unfold coaDiscreteEq
  set S₁ := Real.sqrt (V_M * V_S)
  set S₂ := Real.sqrt (V_M ^ 2 + 4 * V_M * V_S)
  have hsq1 : S₁ ^ 2 = V_M * V_S := Real.sq_sqrt (by positivity)
  have hsq2 : S₂ ^ 2 = V_M ^ 2 + 4 * V_M * V_S := Real.sq_sqrt (by positivity)
  have hpos1 : 0 < S₁ := Real.sqrt_pos.mpr (by positivity)
  have hpos2 : 0 < S₂ := Real.sqrt_pos.mpr (by positivity)
  constructor
  · have hlt : (2 * S₁) ^ 2 < S₂ ^ 2 := by nlinarith [hsq1, hsq2]
    nlinarith
  · have hlt : S₂ ^ 2 < (2 * S₁ + V_M) ^ 2 := by nlinarith [hsq1, hsq2, mul_pos hVM hpos1]
    nlinarith

/-- Source: kimura1965_continuum. -/
theorem coaDiscreteEq_bounds_haploid {V_M V_S : ℝ} (hVM : 0 < V_M) (hVS : 0 < V_S) :
    coaVarianceHaploid V_M V_S < coaDiscreteEq V_M V_S ∧
      coaDiscreteEq V_M V_S < coaVarianceHaploid V_M V_S + V_M :=
  coaDiscreteEq_bounds hVM hVS

/-- Source: kimura1965_continuum. -/
theorem coaDiscreteEq_ratio_tendsto_one {V_S : ℝ} (hVS : 0 < V_S) :
    Tendsto (fun V_M : ℝ => coaDiscreteEq V_M V_S / coaVarianceHaploid V_M V_S)
      (𝓝[>] 0) (𝓝 1) := by
  have hlo : ∀ᶠ V_M in 𝓝[>] (0 : ℝ),
      (1 : ℝ) ≤ coaDiscreteEq V_M V_S / coaVarianceHaploid V_M V_S := by
    filter_upwards [self_mem_nhdsWithin] with V_M hVM
    have hVM' : 0 < V_M := hVM
    have hpos : 0 < coaVarianceHaploid V_M V_S := Real.sqrt_pos.mpr (mul_pos hVM' hVS)
    exact le_of_lt ((one_lt_div hpos).mpr (coaDiscreteEq_bounds_haploid hVM' hVS).1)
  have hhi : ∀ᶠ V_M in 𝓝[>] (0 : ℝ),
      coaDiscreteEq V_M V_S / coaVarianceHaploid V_M V_S ≤ 1 + Real.sqrt (V_M / V_S) := by
    filter_upwards [self_mem_nhdsWithin] with V_M hVM
    have hVM' : 0 < V_M := hVM
    have hpos : 0 < coaVarianceHaploid V_M V_S := Real.sqrt_pos.mpr (mul_pos hVM' hVS)
    have hlt := (coaDiscreteEq_bounds_haploid hVM' hVS).2
    have hdiv : coaDiscreteEq V_M V_S / coaVarianceHaploid V_M V_S <
        1 + V_M / coaVarianceHaploid V_M V_S := by
      have h1 := (div_lt_div_iff_of_pos_right hpos).mpr hlt
      rwa [add_div, div_self (ne_of_gt hpos)] at h1
    have hsqrt_eq : V_M / coaVarianceHaploid V_M V_S = Real.sqrt (V_M / V_S) := by
      unfold coaVarianceHaploid
      rw [div_eq_iff (ne_of_gt (Real.sqrt_pos.mpr (mul_pos hVM' hVS)))]
      rw [← Real.sqrt_mul (le_of_lt (div_pos hVM' hVS))]
      have harg : V_M / V_S * (V_M * V_S) = V_M ^ 2 := by
        field_simp [ne_of_gt hVS]
      rw [harg, Real.sqrt_sq (le_of_lt hVM')]
    linarith
  have htop : Tendsto (fun V_M : ℝ => 1 + Real.sqrt (V_M / V_S)) (𝓝[>] 0) (𝓝 1) := by
    have hc : Continuous (fun V_M : ℝ => 1 + Real.sqrt (V_M / V_S)) := by fun_prop
    have ht : Tendsto (fun V_M : ℝ => 1 + Real.sqrt (V_M / V_S))
        (𝓝[>] (0 : ℝ)) (𝓝 (1 + Real.sqrt (0 / V_S))) :=
      (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    simpa only [zero_div, Real.sqrt_zero, add_zero] using ht
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htop hlo hhi

/-- Source: kimura1965_continuum. -/
noncomputable def coaGaussianDensity (V x : ℝ) : ℝ :=
  (Real.sqrt (2 * Real.pi * V))⁻¹ * Real.exp (-x ^ 2 / (2 * V))

/-- Source: kimura1965_continuum. -/
noncomputable def coaGaussianFitness (V_S x : ℝ) : ℝ :=
  Real.exp (-x ^ 2 / (2 * V_S))

/-- Source: kimura1965_continuum. -/
theorem coaGaussianDensity_integral_eq_one {V : ℝ} (hV : 0 < V) :
    ∫ x : ℝ, coaGaussianDensity V x = 1 := by
  unfold coaGaussianDensity
  rw [integral_const_mul]
  have hfn : (fun x : ℝ => Real.exp (-x ^ 2 / (2 * V))) =
      fun x : ℝ => Real.exp (-(1 / (2 * V)) * x ^ 2) := by
    funext x; ring_nf
  rw [hfn, integral_gaussian]
  have hpiV : Real.pi / (1 / (2 * V)) = 2 * Real.pi * V := by
    field_simp [ne_of_gt hV]
  rw [hpiV]
  have hsq : Real.sqrt (2 * Real.pi * V) ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.mpr (by positivity))
  exact inv_mul_cancel₀ hsq

/-- Source: kimura1965_continuum. -/
theorem coaSelection_normalizer {V V_S : ℝ} (hV : 0 < V) (hVS : 0 < V_S) :
    ∫ x : ℝ, coaGaussianFitness V_S x * coaGaussianDensity V x =
      Real.sqrt (V_S / (V + V_S)) := by
  unfold coaGaussianFitness coaGaussianDensity
  have hfn : (fun x : ℝ => Real.exp (-x ^ 2 / (2 * V_S)) *
      ((Real.sqrt (2 * Real.pi * V))⁻¹ * Real.exp (-x ^ 2 / (2 * V)))) =
      fun x : ℝ => (Real.sqrt (2 * Real.pi * V))⁻¹ *
        Real.exp (-((V + V_S) / (2 * V * V_S)) * x ^ 2) := by
    funext x
    rw [← mul_assoc, mul_comm (Real.exp (-x ^ 2 / (2 * V_S))), mul_assoc, ← Real.exp_add]
    congr 2
    field_simp [ne_of_gt hV, ne_of_gt hVS]
    ring
  rw [hfn, integral_const_mul, integral_gaussian]
  have harg : Real.pi / ((V + V_S) / (2 * V * V_S)) =
      (2 * Real.pi * V) * (V_S / (V + V_S)) := by
    have hsum : V + V_S ≠ 0 := by linarith
    field_simp [ne_of_gt hV, ne_of_gt hVS, hsum]
  rw [harg, Real.sqrt_mul (x := 2 * Real.pi * V) (by positivity)]
  have hsq : Real.sqrt (2 * Real.pi * V) ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.mpr (by positivity))
  rw [← mul_assoc, inv_mul_cancel₀ hsq, one_mul]

/-- Source: kimura1965_continuum. -/
theorem coaSelection_postDensity {V V_S : ℝ} (hV : 0 < V) (hVS : 0 < V_S) (x : ℝ) :
    coaGaussianFitness V_S x * coaGaussianDensity V x /
        (∫ t : ℝ, coaGaussianFitness V_S t * coaGaussianDensity V t) =
      coaGaussianDensity (V * V_S / (V + V_S)) x := by
  rw [coaSelection_normalizer hV hVS]
  unfold coaGaussianFitness coaGaussianDensity
  have hsum : 0 < V + V_S := add_pos hV hVS
  have hexp : Real.exp (-x ^ 2 / (2 * V_S)) * Real.exp (-x ^ 2 / (2 * V)) =
      Real.exp (-x ^ 2 / (2 * (V * V_S / (V + V_S)))) := by
    rw [← Real.exp_add]
    congr 1
    field_simp [ne_of_gt hV, ne_of_gt hVS, ne_of_gt hsum]
    ring
  have hsq : Real.sqrt (2 * Real.pi * V) * Real.sqrt (V_S / (V + V_S)) =
      Real.sqrt (2 * Real.pi * (V * V_S / (V + V_S))) := by
    rw [← Real.sqrt_mul (by positivity)]
    congr 1
    field_simp [ne_of_gt hsum]
  calc
    Real.exp (-x ^ 2 / (2 * V_S)) *
        ((Real.sqrt (2 * Real.pi * V))⁻¹ * Real.exp (-x ^ 2 / (2 * V))) /
        Real.sqrt (V_S / (V + V_S))
      = (Real.sqrt (2 * Real.pi * V) * Real.sqrt (V_S / (V + V_S)))⁻¹ *
          (Real.exp (-x ^ 2 / (2 * V_S)) * Real.exp (-x ^ 2 / (2 * V))) := by
        rw [mul_inv]
        ring
    _ = (Real.sqrt (2 * Real.pi * (V * V_S / (V + V_S))))⁻¹ *
          Real.exp (-x ^ 2 / (2 * (V * V_S / (V + V_S)))) := by
        rw [hsq, hexp]

/-- Source: kimura1965_continuum. -/
theorem coaGaussian_convolution {V₁ V₂ : ℝ} (hV₁ : 0 < V₁) (hV₂ : 0 < V₂) (y : ℝ) :
    (∫ x : ℝ, coaGaussianDensity V₂ (y - x) * coaGaussianDensity V₁ x) =
      coaGaussianDensity (V₁ + V₂) y := by
  unfold coaGaussianDensity
  have hsum : 0 < V₁ + V₂ := add_pos hV₁ hV₂
  set b : ℝ := (V₁ + V₂) / (2 * V₁ * V₂)
  set μ : ℝ := V₁ * y / (V₁ + V₂)
  have hfn : (fun x : ℝ =>
      (Real.sqrt (2 * Real.pi * V₂))⁻¹ * Real.exp (-(y - x) ^ 2 / (2 * V₂)) *
        ((Real.sqrt (2 * Real.pi * V₁))⁻¹ * Real.exp (-x ^ 2 / (2 * V₁)))) =
      fun x : ℝ =>
        ((Real.sqrt (2 * Real.pi * V₂))⁻¹ * (Real.sqrt (2 * Real.pi * V₁))⁻¹ *
          Real.exp (-y ^ 2 / (2 * (V₁ + V₂)))) * Real.exp (-b * (x - μ) ^ 2) := by
    funext x
    have hexp : -(y - x) ^ 2 / (2 * V₂) + -x ^ 2 / (2 * V₁) =
        -y ^ 2 / (2 * (V₁ + V₂)) + -b * (x - μ) ^ 2 := by
      dsimp only [b, μ]
      field_simp [ne_of_gt hV₁, ne_of_gt hV₂, ne_of_gt hsum]
      ring
    calc
      (Real.sqrt (2 * Real.pi * V₂))⁻¹ * Real.exp (-(y - x) ^ 2 / (2 * V₂)) *
          ((Real.sqrt (2 * Real.pi * V₁))⁻¹ * Real.exp (-x ^ 2 / (2 * V₁)))
        = (Real.sqrt (2 * Real.pi * V₂))⁻¹ * (Real.sqrt (2 * Real.pi * V₁))⁻¹ *
            (Real.exp (-(y - x) ^ 2 / (2 * V₂)) * Real.exp (-x ^ 2 / (2 * V₁))) := by ring
      _ = (Real.sqrt (2 * Real.pi * V₂))⁻¹ * (Real.sqrt (2 * Real.pi * V₁))⁻¹ *
            Real.exp (-y ^ 2 / (2 * (V₁ + V₂)) + -b * (x - μ) ^ 2) := by
          rw [← Real.exp_add, hexp]
      _ = ((Real.sqrt (2 * Real.pi * V₂))⁻¹ * (Real.sqrt (2 * Real.pi * V₁))⁻¹ *
            Real.exp (-y ^ 2 / (2 * (V₁ + V₂)))) * Real.exp (-b * (x - μ) ^ 2) := by
          rw [Real.exp_add]
          ring
  rw [hfn, integral_const_mul,
    MeasureTheory.integral_sub_right_eq_self (fun x : ℝ => Real.exp (-b * x ^ 2)) μ,
    integral_gaussian]
  have hpi : Real.pi / b = 2 * Real.pi * V₁ * V₂ / (V₁ + V₂) := by
    dsimp only [b]
    field_simp [ne_of_gt hV₁, ne_of_gt hV₂, ne_of_gt hsum]
  rw [hpi]
  have hsq1 : Real.sqrt (2 * Real.pi * V₁) ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.mpr (by positivity))
  have hsq2 : Real.sqrt (2 * Real.pi * V₂) ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.mpr (by positivity))
  have hsqsum : Real.sqrt (2 * Real.pi * (V₁ + V₂)) ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.mpr (by positivity))
  have hcoef : (Real.sqrt (2 * Real.pi * V₂))⁻¹ * (Real.sqrt (2 * Real.pi * V₁))⁻¹ *
      Real.sqrt (2 * Real.pi * V₁ * V₂ / (V₁ + V₂)) =
      (Real.sqrt (2 * Real.pi * (V₁ + V₂)))⁻¹ := by
    have hmul : Real.sqrt (2 * Real.pi * V₁ * V₂ / (V₁ + V₂)) *
        Real.sqrt (2 * Real.pi * (V₁ + V₂)) =
        Real.sqrt (2 * Real.pi * V₂) * Real.sqrt (2 * Real.pi * V₁) := by
      rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
      congr 1
      field_simp [ne_of_gt hsum]
    rw [← mul_inv, inv_mul_eq_iff_eq_mul₀ (mul_ne_zero hsq2 hsq1)]
    have hmul' : Real.sqrt (2 * Real.pi * V₁ * V₂ / (V₁ + V₂)) =
        Real.sqrt (2 * Real.pi * V₂) * Real.sqrt (2 * Real.pi * V₁) *
          (Real.sqrt (2 * Real.pi * (V₁ + V₂)))⁻¹ := by
      rw [← hmul, mul_inv_cancel_right₀ hsqsum]
    exact hmul'
  calc
    (Real.sqrt (2 * Real.pi * V₂))⁻¹ * (Real.sqrt (2 * Real.pi * V₁))⁻¹ *
        Real.exp (-y ^ 2 / (2 * (V₁ + V₂))) *
        Real.sqrt (2 * Real.pi * V₁ * V₂ / (V₁ + V₂))
      = ((Real.sqrt (2 * Real.pi * V₂))⁻¹ * (Real.sqrt (2 * Real.pi * V₁))⁻¹ *
          Real.sqrt (2 * Real.pi * V₁ * V₂ / (V₁ + V₂))) *
          Real.exp (-y ^ 2 / (2 * (V₁ + V₂))) := by ring
    _ = (Real.sqrt (2 * Real.pi * (V₁ + V₂)))⁻¹ *
          Real.exp (-y ^ 2 / (2 * (V₁ + V₂))) := by rw [hcoef]

/-- Source: kimura1965_continuum. -/
theorem kimura_coa_integral_recursion {V V_S V_M : ℝ}
    (hV : 0 < V) (hVS : 0 < V_S) (hVM : 0 < V_M) (y : ℝ) :
    (∫ x : ℝ, coaGaussianDensity V_M (y - x) *
        (coaGaussianFitness V_S x * coaGaussianDensity V x /
          (∫ t : ℝ, coaGaussianFitness V_S t * coaGaussianDensity V t))) =
      coaGaussianDensity (coaStep V_M V_S V) y := by
  have hfn : (fun x : ℝ => coaGaussianDensity V_M (y - x) *
      (coaGaussianFitness V_S x * coaGaussianDensity V x /
        (∫ t : ℝ, coaGaussianFitness V_S t * coaGaussianDensity V t))) =
      fun x : ℝ => coaGaussianDensity V_M (y - x) *
        coaGaussianDensity (V * V_S / (V + V_S)) x := by
    funext x
    rw [coaSelection_postDensity hV hVS x]
  rw [hfn, coaGaussian_convolution (div_pos (mul_pos hV hVS) (add_pos hV hVS)) hVM y]
  rfl

/-- Source: kimura1965_continuum. -/
theorem kimura_coa_fixed_point_density {V_M V_S : ℝ}
    (hVM : 0 < V_M) (hVS : 0 < V_S) (y : ℝ) :
    (∫ x : ℝ, coaGaussianDensity V_M (y - x) *
        (coaGaussianFitness V_S x * coaGaussianDensity (coaDiscreteEq V_M V_S) x /
          (∫ t : ℝ, coaGaussianFitness V_S t *
            coaGaussianDensity (coaDiscreteEq V_M V_S) t))) =
      coaGaussianDensity (coaDiscreteEq V_M V_S) y := by
  have hpos : 0 < coaDiscreteEq V_M V_S := coaDiscreteEq_pos hVM hVS
  rw [kimura_coa_integral_recursion hpos hVS hVM y,
    (coaStep_fixedPoint_iff hVM hVS hpos).mpr rfl]

/-- Source: kimura1965_continuum. -/
noncomputable def coaStepDiploid (V_M V_S V : ℝ) : ℝ :=
  V * (2 * V_S) / (V + 2 * V_S) + V_M

/-- Source: kimura1965_continuum. -/
noncomputable def coaDiscreteEqDiploid (V_M V_S : ℝ) : ℝ :=
  coaDiscreteEq V_M (2 * V_S)

/-- Source: kimura1965_continuum. -/
theorem coaDiscreteEqDiploid_pos {V_M V_S : ℝ} (hVM : 0 < V_M) (hVS : 0 < V_S) :
    0 < coaDiscreteEqDiploid V_M V_S :=
  coaDiscreteEq_pos hVM (by positivity)

/-- Source: kimura1965_continuum. -/
theorem coaStepDiploid_fixedPoint_iff {V_M V_S V : ℝ}
    (hVM : 0 < V_M) (hVS : 0 < V_S) (hV : 0 < V) :
    coaStepDiploid V_M V_S V = V ↔ V = coaDiscreteEqDiploid V_M V_S :=
  coaStep_fixedPoint_iff hVM (by positivity) hV

/-- Source: kimura1965_continuum. -/
theorem coaStepDiploid_tendsto_eq {V_M V_S V₀ : ℝ}
    (hVM : 0 < V_M) (hVS : 0 < V_S) (hV₀ : 0 < V₀) :
    Tendsto (fun n : ℕ => (coaStepDiploid V_M V_S)^[n] V₀)
      atTop (𝓝 (coaDiscreteEqDiploid V_M V_S)) :=
  coaStep_tendsto_eq hVM (by positivity) hV₀

/-- Source: kimura1965_continuum. -/
theorem coaDiscreteEqDiploid_bounds {V_M V_S : ℝ} (hVM : 0 < V_M) (hVS : 0 < V_S) :
    coaVarianceDiploid V_M V_S < coaDiscreteEqDiploid V_M V_S ∧
      coaDiscreteEqDiploid V_M V_S < coaVarianceDiploid V_M V_S + V_M := by
  have h := coaDiscreteEq_bounds hVM (show (0 : ℝ) < 2 * V_S by positivity)
  have heq : Real.sqrt (V_M * (2 * V_S)) = coaVarianceDiploid V_M V_S := by
    unfold coaVarianceDiploid
    ring_nf
  simpa only [coaDiscreteEqDiploid, heq] using h

/-- Source: kimura1965_continuum. -/
theorem coaDiscreteEqDiploid_ratio_tendsto_one {V_S : ℝ} (hVS : 0 < V_S) :
    Tendsto (fun V_M : ℝ => coaDiscreteEqDiploid V_M V_S / coaVarianceDiploid V_M V_S)
      (𝓝[>] 0) (𝓝 1) := by
  have h := coaDiscreteEq_ratio_tendsto_one (show (0 : ℝ) < 2 * V_S by positivity)
  refine h.congr fun V_M => ?_
  unfold coaDiscreteEqDiploid coaVarianceDiploid coaVarianceHaploid
  congr 2
  ring

/-- Source: kimura1965_continuum. -/
theorem kimura_coa_diploid_integral_recursion {V V_S V_M : ℝ}
    (hV : 0 < V) (hVS : 0 < V_S) (hVM : 0 < V_M) (y : ℝ) :
    (∫ x : ℝ, coaGaussianDensity V_M (y - x) *
        (coaGaussianFitness (2 * V_S) x * coaGaussianDensity V x /
          (∫ t : ℝ, coaGaussianFitness (2 * V_S) t * coaGaussianDensity V t))) =
      coaGaussianDensity (coaStepDiploid V_M V_S V) y :=
  kimura_coa_integral_recursion hV (by positivity) hVM y

/-- Source: kimura1965_continuum. -/
theorem kimura_coa_diploid_fixed_point_density {V_M V_S : ℝ}
    (hVM : 0 < V_M) (hVS : 0 < V_S) (y : ℝ) :
    (∫ x : ℝ, coaGaussianDensity V_M (y - x) *
        (coaGaussianFitness (2 * V_S) x *
            coaGaussianDensity (coaDiscreteEqDiploid V_M V_S) x /
          (∫ t : ℝ, coaGaussianFitness (2 * V_S) t *
            coaGaussianDensity (coaDiscreteEqDiploid V_M V_S) t))) =
      coaGaussianDensity (coaDiscreteEqDiploid V_M V_S) y :=
  kimura_coa_fixed_point_density hVM (by positivity) y

end ContinuumVsHouseOfCards

section PolyploidyAndHaplodiploidy

/-- Source: crow_kimura1970, ch. 3; wright1938. -/
noncomputable def autotetraploidThetaStep (N u F θ : ℝ) : ℝ :=
  (1 - u) ^ 2 * ((1 / (4 * N)) * (1 + 3 * F) + (1 - 1 / N) * θ)

/-- Source: crow_kimura1970, ch. 3; wright1938. -/
noncomputable def autotetraploidFStep (N α u F θ : ℝ) : ℝ :=
  (1 - u) ^ 2 * ((1 / 3) * (α + (1 - α) * F)) + (2 / 3) * autotetraploidThetaStep N u F θ

/-- Source: crow_kimura1970, ch. 3; wright1938. -/
noncomputable def autotetraploidC (N u : ℝ) : ℝ :=
  (1 - u) ^ 2 / (4 * N * (1 - (1 - u) ^ 2) + 4 * (1 - u) ^ 2)

/-- Source: crow_kimura1970, ch. 3; wright1938. -/
noncomputable def autotetraploidFeq (N α u : ℝ) : ℝ :=
  (((1 - u) ^ 2 / 3) * α + (2 / 3) * autotetraploidC N u) /
    (1 - ((1 - u) ^ 2 / 3) * (1 - α) - 2 * autotetraploidC N u)

/-- Source: crow_kimura1970, ch. 3; wright1938. -/
noncomputable def autotetraploidThetaEq (N α u : ℝ) : ℝ :=
  autotetraploidC N u * (1 + 3 * autotetraploidFeq N α u)

private theorem autotetraploidC_bounds {N u : ℝ} (hN : 1 ≤ N) (hu0 : 0 < u) (hu1 : u < 1) :
    0 < autotetraploidC N u ∧ 4 * autotetraploidC N u < 1 := by
  unfold autotetraploidC
  set γ : ℝ := (1 - u) ^ 2
  have hγ0 : 0 < γ := sq_pos_of_pos (sub_pos.mpr hu1)
  have hγ1 : γ < 1 := by
    have : 1 - u < 1 := by linarith
    have : 0 < 1 - u := sub_pos.mpr hu1
    nlinarith
  have hden : 0 < 4 * N * (1 - γ) + 4 * γ := by nlinarith
  refine ⟨div_pos hγ0 hden, ?_⟩
  rw [show 4 * (γ / (4 * N * (1 - γ) + 4 * γ)) = 4 * γ / (4 * N * (1 - γ) + 4 * γ) by ring,
    div_lt_one hden]
  nlinarith

private theorem autotetraploidDen_pos {N α u : ℝ} (hN : 1 ≤ N) (hα0 : 0 ≤ α)
    (hu0 : 0 < u) (hu1 : u < 1) :
    0 < 1 - ((1 - u) ^ 2 / 3) * (1 - α) - 2 * autotetraploidC N u := by
  have ⟨_, hc1⟩ := autotetraploidC_bounds hN hu0 hu1
  have hγ0 : 0 < (1 - u) ^ 2 := sq_pos_of_pos (sub_pos.mpr hu1)
  have hγ1 : (1 - u) ^ 2 < 1 := by nlinarith
  nlinarith

/-- Source: crow_kimura1970, ch. 3; wright1938. -/
theorem autotetraploid_eq_fixed {N α u : ℝ} (hN : 1 ≤ N) (hα0 : 0 ≤ α)
    (hu0 : 0 < u) (hu1 : u < 1) :
    autotetraploidFStep N α u (autotetraploidFeq N α u) (autotetraploidThetaEq N α u) =
        autotetraploidFeq N α u ∧
      autotetraploidThetaStep N u (autotetraploidFeq N α u) (autotetraploidThetaEq N α u) =
        autotetraploidThetaEq N α u := by
  set γ : ℝ := (1 - u) ^ 2
  have hγ0 : 0 < γ := sq_pos_of_pos (sub_pos.mpr hu1)
  have hγ1 : γ < 1 := by nlinarith
  have hNpos : (0 : ℝ) < N := by linarith
  have hdenC : 4 * N * (1 - γ) + 4 * γ ≠ 0 := by nlinarith
  have hdenF : 1 - (γ / 3) * (1 - α) - 2 * autotetraploidC N u ≠ 0 :=
    ne_of_gt (autotetraploidDen_pos hN hα0 hu0 hu1)
  have hθ : autotetraploidThetaStep N u (autotetraploidFeq N α u)
      (autotetraploidThetaEq N α u) = autotetraploidThetaEq N α u := by
    unfold autotetraploidThetaStep autotetraploidThetaEq autotetraploidC
    set F := autotetraploidFeq N α u
    set D := 4 * N * (1 - (1 - u) ^ 2) + 4 * (1 - u) ^ 2
    have hD : D ≠ 0 := hdenC
    have hN0 : N ≠ 0 := ne_of_gt hNpos
    have h1 : (1 - u) ^ 2 * (1 / (4 * N) + (1 - 1 / N) * ((1 - u) ^ 2 / D)) =
        (1 - u) ^ 2 / D := by
      refine mul_right_cancel₀ hD ?_
      refine mul_right_cancel₀ hN0 ?_
      have hmulD : (1 - u) ^ 2 / D * D = (1 - u) ^ 2 := div_mul_cancel₀ _ hD
      have hmulN : (1 / N) * N = 1 := one_div_mul_cancel hN0
      have hmul4N : (1 / (4 * N)) * N = 1 / 4 := by field_simp [hN0]
      calc
        (1 - u) ^ 2 * (1 / (4 * N) + (1 - 1 / N) * ((1 - u) ^ 2 / D)) * D * N
          = (1 - u) ^ 2 * (D * ((1 / (4 * N)) * N) +
              (N - (1 / N) * N) * ((1 - u) ^ 2 / D * D)) := by ring
        _ = (1 - u) ^ 2 * (D * (1 / 4) + (N - 1) * (1 - u) ^ 2) := by rw [hmul4N, hmulN, hmulD]
        _ = (1 - u) ^ 2 * N := by dsimp only [D]; ring
        _ = (1 - u) ^ 2 / D * D * N := by rw [hmulD]
    calc
      (1 - u) ^ 2 * (1 / (4 * N) * (1 + 3 * F) + (1 - 1 / N) * ((1 - u) ^ 2 / D * (1 + 3 * F)))
        = (1 - u) ^ 2 * (1 / (4 * N) + (1 - 1 / N) * ((1 - u) ^ 2 / D)) * (1 + 3 * F) := by ring
      _ = (1 - u) ^ 2 / D * (1 + 3 * F) := by rw [h1]
  refine ⟨?_, hθ⟩
  rw [autotetraploidFStep, hθ]
  unfold autotetraploidThetaEq autotetraploidFeq
  set c := autotetraploidC N u
  set B := 1 - (1 - u) ^ 2 / 3 * (1 - α) - 2 * c
  have hB : B ≠ 0 := hdenF
  have hmulB : ((1 - u) ^ 2 / 3 * α + 2 / 3 * c) / B * B = (1 - u) ^ 2 / 3 * α + 2 / 3 * c :=
    div_mul_cancel₀ _ hB
  refine mul_right_cancel₀ hB ?_
  calc
    ((1 - u) ^ 2 * (1 / 3 * (α + (1 - α) * (((1 - u) ^ 2 / 3 * α + 2 / 3 * c) / B))) +
        2 / 3 * (c * (1 + 3 * (((1 - u) ^ 2 / 3 * α + 2 / 3 * c) / B)))) * B
      = ((1 - u) ^ 2 / 3 * α + 2 / 3 * c) * B +
          ((1 - u) ^ 2 / 3 * (1 - α) + 2 * c) *
            (((1 - u) ^ 2 / 3 * α + 2 / 3 * c) / B * B) := by ring
    _ = ((1 - u) ^ 2 / 3 * α + 2 / 3 * c) * (B + ((1 - u) ^ 2 / 3 * (1 - α) + 2 * c)) := by
        rw [hmulB]; ring
    _ = (1 - u) ^ 2 / 3 * α + 2 / 3 * c := by dsimp only [B]; ring
    _ = ((1 - u) ^ 2 / 3 * α + 2 / 3 * c) / B * B := hmulB.symm

/-- Source: crow_kimura1970, ch. 3; wright1938. -/
theorem autotetraploidFeq_strictMono_in_alpha {N u α₁ α₂ : ℝ} (hN : 1 ≤ N)
    (hu0 : 0 < u) (hu1 : u < 1) (hα₁ : 0 ≤ α₁) (hα : α₁ < α₂) :
    autotetraploidFeq N α₁ u < autotetraploidFeq N α₂ u := by
  have ⟨hc0, hc1⟩ := autotetraploidC_bounds hN hu0 hu1
  have hγ0 : 0 < (1 - u) ^ 2 := sq_pos_of_pos (sub_pos.mpr hu1)
  have hγ1 : (1 - u) ^ 2 < 1 := by nlinarith
  have hd1 : 0 < 1 - ((1 - u) ^ 2 / 3) * (1 - α₁) - 2 * autotetraploidC N u :=
    autotetraploidDen_pos hN hα₁ hu0 hu1
  have hd2 : 0 < 1 - ((1 - u) ^ 2 / 3) * (1 - α₂) - 2 * autotetraploidC N u :=
    autotetraploidDen_pos hN (le_trans hα₁ (le_of_lt hα)) hu0 hu1
  unfold autotetraploidFeq
  rw [div_lt_div_iff₀ hd1 hd2]
  have hgap : 0 < 1 - (1 - u) ^ 2 / 3 - 8 / 3 * autotetraploidC N u := by linarith
  have hdiff : ((1 - u) ^ 2 / 3 * α₂ + 2 / 3 * autotetraploidC N u) *
      (1 - (1 - u) ^ 2 / 3 * (1 - α₁) - 2 * autotetraploidC N u) -
      ((1 - u) ^ 2 / 3 * α₁ + 2 / 3 * autotetraploidC N u) *
      (1 - (1 - u) ^ 2 / 3 * (1 - α₂) - 2 * autotetraploidC N u) =
      ((1 - u) ^ 2 / 3) * (α₂ - α₁) * (1 - (1 - u) ^ 2 / 3 - 8 / 3 * autotetraploidC N u) := by
    ring
  nlinarith [mul_pos (mul_pos (div_pos hγ0 (by norm_num : (0 : ℝ) < 3)) (sub_pos.mpr hα)) hgap]

/-- Source: crow_kimura1970, ch. 3; wright1938. -/
noncomputable def autotetraploidInfFStep (α u F : ℝ) : ℝ :=
  (1 - u) ^ 2 * ((1 / 3) * (α + (1 - α) * F))

/-- Source: crow_kimura1970, ch. 3; wright1938. -/
noncomputable def autotetraploidInfFeq (α u : ℝ) : ℝ :=
  ((1 - u) ^ 2 * α / 3) / (1 - (1 - u) ^ 2 * (1 - α) / 3)

/-- Source: crow_kimura1970, ch. 3; wright1938. -/
theorem autotetraploidC_tendsto_zero {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    Tendsto (fun N : ℕ => autotetraploidC ((N : ℝ) + 1) u) atTop (𝓝 0) := by
  unfold autotetraploidC
  have hγ1 : (1 - u) ^ 2 < 1 := by
    have : 0 < 1 - u := sub_pos.mpr hu1
    have : 1 - u < 1 := by linarith
    nlinarith
  have hc : 0 < 4 * (1 - (1 - u) ^ 2) := by linarith
  have hnat : Tendsto (fun N : ℕ => (N : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hden : Tendsto (fun N : ℕ => 4 * ((N : ℝ) + 1) * (1 - (1 - u) ^ 2) + 4 * (1 - u) ^ 2)
      atTop atTop := by
    have h1 : (fun N : ℕ => 4 * ((N : ℝ) + 1) * (1 - (1 - u) ^ 2) + 4 * (1 - u) ^ 2) =
        fun N : ℕ => (4 * (1 - (1 - u) ^ 2)) * (N : ℝ) + 4 := by
      funext N; ring
    rw [h1]
    exact (hnat.const_mul_atTop hc).atTop_add tendsto_const_nhds
  exact tendsto_const_nhds.div_atTop hden

/-- Source: crow_kimura1970, ch. 3; wright1938. -/
theorem autotetraploidFeq_tendsto_inf_pop {α u : ℝ} (hα : 0 ≤ α) (hu0 : 0 < u) (hu1 : u < 1) :
    Tendsto (fun N : ℕ => autotetraploidFeq ((N : ℝ) + 1) α u) atTop
      (𝓝 (autotetraploidInfFeq α u)) := by
  unfold autotetraploidFeq autotetraploidInfFeq
  have hc := autotetraploidC_tendsto_zero hu0 hu1
  have hnum : Tendsto (fun N : ℕ =>
      ((1 - u) ^ 2 / 3) * α + (2 / 3) * autotetraploidC ((N : ℝ) + 1) u)
      atTop (𝓝 ((1 - u) ^ 2 * α / 3)) := by
    have h := (tendsto_const_nhds (x := ((1 - u) ^ 2 / 3) * α)).add (hc.const_mul (2 / 3 : ℝ))
    have hval : ((1 - u) ^ 2 / 3) * α + (2 / 3) * 0 = (1 - u) ^ 2 * α / 3 := by ring
    rwa [hval] at h
  have hden : Tendsto (fun N : ℕ =>
      1 - ((1 - u) ^ 2 / 3) * (1 - α) - 2 * autotetraploidC ((N : ℝ) + 1) u)
      atTop (𝓝 (1 - (1 - u) ^ 2 * (1 - α) / 3)) := by
    have h := (tendsto_const_nhds (x := 1 - ((1 - u) ^ 2 / 3) * (1 - α))).sub
      (hc.const_mul (2 : ℝ))
    have hval : 1 - ((1 - u) ^ 2 / 3) * (1 - α) - 2 * 0 =
        1 - (1 - u) ^ 2 * (1 - α) / 3 := by ring
    rwa [hval] at h
  have hγ0 : 0 < (1 - u) ^ 2 := sq_pos_of_pos (sub_pos.mpr hu1)
  have hγ1 : (1 - u) ^ 2 < 1 := by nlinarith
  have hden_ne : 1 - (1 - u) ^ 2 * (1 - α) / 3 ≠ 0 := by nlinarith
  exact hnum.div hden hden_ne

/-- Source: crow_kimura1970, ch. 3; wright1938. -/
theorem autotetraploidInfFeq_fixed {α u : ℝ} (hα : 0 ≤ α) (hu0 : 0 < u) (hu1 : u < 1) :
    autotetraploidInfFStep α u (autotetraploidInfFeq α u) = autotetraploidInfFeq α u := by
  unfold autotetraploidInfFStep autotetraploidInfFeq
  have hγ0 : 0 < (1 - u) ^ 2 := sq_pos_of_pos (sub_pos.mpr hu1)
  have hγ1 : (1 - u) ^ 2 < 1 := by nlinarith
  have hden : 1 - (1 - u) ^ 2 * (1 - α) / 3 ≠ 0 := by nlinarith
  refine mul_right_cancel₀ hden ?_
  have hmul : ((1 - u) ^ 2 * α / 3) / (1 - (1 - u) ^ 2 * (1 - α) / 3) *
      (1 - (1 - u) ^ 2 * (1 - α) / 3) = (1 - u) ^ 2 * α / 3 :=
    div_mul_cancel₀ _ hden
  calc
    (1 - u) ^ 2 * (1 / 3 * (α + (1 - α) *
        (((1 - u) ^ 2 * α / 3) / (1 - (1 - u) ^ 2 * (1 - α) / 3)))) *
        (1 - (1 - u) ^ 2 * (1 - α) / 3)
      = (1 - u) ^ 2 * α / 3 * (1 - (1 - u) ^ 2 * (1 - α) / 3) +
          (1 - u) ^ 2 * (1 - α) / 3 *
            (((1 - u) ^ 2 * α / 3) / (1 - (1 - u) ^ 2 * (1 - α) / 3) *
              (1 - (1 - u) ^ 2 * (1 - α) / 3)) := by ring
    _ = (1 - u) ^ 2 * α / 3 := by rw [hmul]; ring
    _ = ((1 - u) ^ 2 * α / 3) / (1 - (1 - u) ^ 2 * (1 - α) / 3) *
          (1 - (1 - u) ^ 2 * (1 - α) / 3) := hmul.symm

/-- Source: crow_kimura1970, ch. 3; wright1938. -/
theorem autotetraploidInfFeq_tendsto_zero_mut {α : ℝ} (hα : 0 ≤ α) :
    Tendsto (fun u : ℝ => autotetraploidInfFeq α u) (𝓝[>] 0) (𝓝 (α / (2 + α))) := by
  unfold autotetraploidInfFeq
  have hnum : Tendsto (fun u : ℝ => (1 - u) ^ 2 * α / 3) (𝓝 0) (𝓝 (α / 3)) := by
    have hcont : Continuous (fun u : ℝ => (1 - u) ^ 2 * α / 3) := by fun_prop
    have h := hcont.tendsto 0
    have hval : (1 - (0 : ℝ)) ^ 2 * α / 3 = α / 3 := by ring
    rwa [hval] at h
  have hden : Tendsto (fun u : ℝ => 1 - (1 - u) ^ 2 * (1 - α) / 3)
      (𝓝 0) (𝓝 ((2 + α) / 3)) := by
    have hcont : Continuous (fun u : ℝ => 1 - (1 - u) ^ 2 * (1 - α) / 3) := by fun_prop
    have h := hcont.tendsto 0
    have hval : 1 - (1 - (0 : ℝ)) ^ 2 * (1 - α) / 3 = (2 + α) / 3 := by ring
    rwa [hval] at h
  have hden_ne : (2 + α) / 3 ≠ 0 := by linarith
  have hdiv := hnum.div hden hden_ne
  have hval : (α / 3) / ((2 + α) / 3) = α / (2 + α) := by
    have h2α : 2 + α ≠ 0 := by linarith
    field_simp [h2α]
  rw [hval] at hdiv
  exact hdiv.mono_left nhdsWithin_le_nhds

/-- Source: crow_kimura1970, ch. 3; wright1938. -/
theorem autotetraploidInfFStep_fixed {α : ℝ} (hα : 0 ≤ α) :
    autotetraploidInfFStep α 0 (α / (2 + α)) = α / (2 + α) := by
  unfold autotetraploidInfFStep
  have h2α : 2 + α ≠ 0 := by linarith
  field_simp [h2α]
  ring

/-- Source: crow_kimura1970, ch. 3; wright1938. -/
theorem autotetraploid_neutral_coalescence_rate {N : ℝ} (hN : 1 ≤ N) :
    1 - autotetraploidThetaStep N 0 0 0 = 1 - 1 / (4 * N) ∧
      autotetraploidThetaStep N 0 0 0 = 1 / (4 * N) := by
  unfold autotetraploidThetaStep
  have hN0 : N ≠ 0 := by linarith
  constructor <;> · field_simp [hN0]; ring

/-- Source: crow_kimura1970, ch. 3; wright1938. -/
noncomputable def autotetraploidDecayRate (N : ℝ) : ℝ :=
  ((2 / 3 + 1 / (2 * N)) - Real.sqrt ((2 / 3 + 1 / (2 * N)) ^ 2 - 2 / (3 * N))) / 2

/-- Source: crow_kimura1970, ch. 3; wright1938. -/
theorem autotetraploid_leading_eigenvalue_charpoly {N : ℝ} (hN : 1 ≤ N) :
    let ε := autotetraploidDecayRate N
    ε ^ 2 - (2 / 3 + 1 / (2 * N)) * ε + 1 / (6 * N) = 0 := by
  dsimp only [autotetraploidDecayRate]
  have hNpos : 0 < N := by linarith
  have hdisc : 0 ≤ (2 / 3 + 1 / (2 * N)) ^ 2 - 2 / (3 * N) := by
    have h1 : (2 / 3 + 1 / (2 * N)) ^ 2 - 2 / (3 * N) =
        (4 / 9 : ℝ) + 1 / (4 * N ^ 2) := by
      field_simp [ne_of_gt hNpos]
      ring
    rw [h1]
    positivity
  have hsq := Real.sq_sqrt hdisc
  set a : ℝ := 2 / 3 + 1 / (2 * N)
  set r : ℝ := Real.sqrt (a ^ 2 - 2 / (3 * N))
  have hr : r ^ 2 = a ^ 2 - 2 / (3 * N) := hsq
  calc
    ((a - r) / 2) ^ 2 - a * ((a - r) / 2) + 1 / (6 * N)
      = (r ^ 2 - (a ^ 2 - 2 / (3 * N))) / 4 := by ring
    _ = 0 := by rw [hr]; ring

/-- Source: crow_kimura1970, ch. 3; wright1938. -/
noncomputable def autotetraploidNeutralJac (N : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  ![![1 / 3 + 1 / (2 * N), (2 / 3) * (1 - 1 / N)], ![3 / (4 * N), 1 - 1 / N]]

/-- Source: crow_kimura1970, ch. 3; wright1938. -/
theorem autotetraploidNeutralStep_eq_affine (N : ℝ) (v : Fin 2 → ℝ) :
    ![autotetraploidFStep N 0 0 (v 0) (v 1), autotetraploidThetaStep N 0 (v 0) (v 1)] =
      Matrix.mulVec (autotetraploidNeutralJac N) v + ![1 / (6 * N), 1 / (4 * N)] := by
  ext i
  fin_cases i
  · simp [autotetraploidFStep, autotetraploidThetaStep, autotetraploidNeutralJac,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two, div_eq_mul_inv]
    ring
  · simp [autotetraploidThetaStep, autotetraploidNeutralJac,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two, div_eq_mul_inv]
    ring

/-- Source: crow_kimura1970, ch. 3; wright1938. -/
theorem autotetraploidNeutralJac_det_eq_charpoly (N ε : ℝ) :
    Matrix.det ((1 - ε) • (1 : Matrix (Fin 2) (Fin 2) ℝ) - autotetraploidNeutralJac N) =
      ε ^ 2 - (2 / 3 + 1 / (2 * N)) * ε + 1 / (6 * N) := by
  rw [Matrix.det_fin_two]
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  simp [autotetraploidNeutralJac, div_eq_mul_inv]
  ring

/-- Source: crow_kimura1970, ch. 3; wright1938. -/
theorem autotetraploidNeutralJac_decay_det_zero {N : ℝ} (hN : 1 ≤ N) :
    Matrix.det ((1 - autotetraploidDecayRate N) • (1 : Matrix (Fin 2) (Fin 2) ℝ) -
      autotetraploidNeutralJac N) = 0 := by
  rw [autotetraploidNeutralJac_det_eq_charpoly]
  exact autotetraploid_leading_eigenvalue_charpoly hN

/-- Source: crow_kimura1970, ch. 3; wright1938. -/
theorem autotetraploidNeutralJac_charpoly_eval_zero {N : ℝ} (hN : 1 ≤ N) :
    Polynomial.eval (1 - autotetraploidDecayRate N)
      (autotetraploidNeutralJac N).charpoly = 0 := by
  set lam : ℝ := 1 - autotetraploidDecayRate N
  have heval : Polynomial.eval lam (autotetraploidNeutralJac N).charpoly =
      Matrix.det (lam • (1 : Matrix (Fin 2) (Fin 2) ℝ) - autotetraploidNeutralJac N) := by
    change Polynomial.evalRingHom lam (Matrix.charmatrix (autotetraploidNeutralJac N)).det = _
    rw [RingHom.map_det]
    congr 1
    ext i j
    simp [Matrix.charmatrix, Matrix.scalar_apply, Matrix.diagonal, Matrix.one_apply]
    split_ifs <;> simp
  rw [heval]
  exact autotetraploidNeutralJac_decay_det_zero hN

/-- Source: crow_kimura1970, ch. 3; wright1938. -/
theorem autotetraploid_neutral_coalescence_asymptotic :
    Tendsto (fun N : ℝ => N * autotetraploidDecayRate N) atTop (𝓝 (1 / 4 : ℝ)) := by
  have heq : ∀ᶠ N : ℝ in atTop,
      N * autotetraploidDecayRate N =
        (1 / 3 : ℝ) / ((2 / 3 + 1 / (2 * N)) +
          Real.sqrt ((2 / 3 + 1 / (2 * N)) ^ 2 - 2 / (3 * N))) := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with N hN
    have hNpos : 0 < N := by linarith
    have hdisc : 0 ≤ (2 / 3 + 1 / (2 * N)) ^ 2 - 2 / (3 * N) := by
      have h1 : (2 / 3 + 1 / (2 * N)) ^ 2 - 2 / (3 * N) =
          (4 / 9 : ℝ) + 1 / (4 * N ^ 2) := by
        field_simp [ne_of_gt hNpos]
        ring
      rw [h1]
      positivity
    have hden : 0 < (2 / 3 + 1 / (2 * N)) +
        Real.sqrt ((2 / 3 + 1 / (2 * N)) ^ 2 - 2 / (3 * N)) := by
      have := Real.sqrt_nonneg ((2 / 3 + 1 / (2 * N)) ^ 2 - 2 / (3 * N))
      positivity
    unfold autotetraploidDecayRate
    rw [eq_div_iff (ne_of_gt hden)]
    have hsq := Real.sq_sqrt hdisc
    have hprod : ((2 / 3 + 1 / (2 * N)) -
        Real.sqrt ((2 / 3 + 1 / (2 * N)) ^ 2 - 2 / (3 * N))) *
        ((2 / 3 + 1 / (2 * N)) +
        Real.sqrt ((2 / 3 + 1 / (2 * N)) ^ 2 - 2 / (3 * N))) = 2 / (3 * N) := by
      nlinarith
    calc
      N * (((2 / 3 + 1 / (2 * N)) -
          Real.sqrt ((2 / 3 + 1 / (2 * N)) ^ 2 - 2 / (3 * N))) / 2) *
          ((2 / 3 + 1 / (2 * N)) +
          Real.sqrt ((2 / 3 + 1 / (2 * N)) ^ 2 - 2 / (3 * N)))
        = (N / 2) * (((2 / 3 + 1 / (2 * N)) -
          Real.sqrt ((2 / 3 + 1 / (2 * N)) ^ 2 - 2 / (3 * N))) *
          ((2 / 3 + 1 / (2 * N)) +
          Real.sqrt ((2 / 3 + 1 / (2 * N)) ^ 2 - 2 / (3 * N)))) := by ring
      _ = (N / 2) * (2 / (3 * N)) := by rw [hprod]
      _ = 1 / 3 := by field_simp [ne_of_gt hNpos]
  rw [tendsto_congr' heq]
  have hinv : Tendsto (fun N : ℝ => N⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have hterm1 : Tendsto (fun N : ℝ => 2 / 3 + 1 / (2 * N)) atTop (𝓝 (2 / 3 : ℝ)) := by
    have h1 : (fun N : ℝ => 2 / 3 + 1 / (2 * N)) = fun N => 2 / 3 + (1 / 2) * N⁻¹ := by
      funext N; ring
    rw [h1]
    simpa using (hinv.const_mul (1 / 2 : ℝ)).const_add (2 / 3 : ℝ)
  have hterm2 : Tendsto (fun N : ℝ => 2 / (3 * N)) atTop (𝓝 (0 : ℝ)) := by
    have h1 : (fun N : ℝ => 2 / (3 * N)) = fun N => (2 / 3) * N⁻¹ := by funext N; ring
    rw [h1]
    simpa using hinv.const_mul (2 / 3 : ℝ)
  have hsqrt : Tendsto (fun N : ℝ => Real.sqrt ((2 / 3 + 1 / (2 * N)) ^ 2 - 2 / (3 * N)))
      atTop (𝓝 (2 / 3 : ℝ)) := by
    have hsub := ((hterm1.pow 2).sub hterm2).sqrt
    have hlim : Real.sqrt ((2 / 3 : ℝ) ^ 2 - 0) = 2 / 3 := by
      rw [sub_zero, Real.sqrt_sq (by norm_num)]
    rwa [hlim] at hsub
  have hden := hterm1.add hsqrt
  have hdiv := (tendsto_const_nhds (x := (1 / 3 : ℝ))).div hden
    (by norm_num : (2 / 3 : ℝ) + 2 / 3 ≠ 0)
  have hval : (1 / 3 : ℝ) / (2 / 3 + 2 / 3) = 1 / 4 := by norm_num
  rwa [hval] at hdiv

/-- Source: crow_kimura1970, ch. 3; wright1938. -/
noncomputable def haplodiploidTransition : Fin 3 → Fin 3 → ℝ
  | 0, 0 => 1 / 4
  | 0, 1 => 1 / 2
  | 0, 2 => 1 / 4
  | 1, 0 => 1 / 2
  | 1, 1 => 1 / 2
  | 1, 2 => 0
  | 2, 0 => 1
  | 2, 1 => 0
  | 2, 2 => 0

/-- Source: crow_kimura1970, ch. 3; wright1938. -/
noncomputable def haplodiploidStationary : Fin 3 → ℝ
  | 0 => 4 / 9
  | 1 => 4 / 9
  | 2 => 1 / 9

/-- Source: crow_kimura1970, ch. 3; wright1938. -/
noncomputable def haplodiploidCoalProb (N_f N_m : ℝ) : Fin 3 → ℝ
  | 0 => 1 / (8 * N_f) + 1 / (4 * N_m)
  | 1 => 1 / (4 * N_f)
  | 2 => 1 / (2 * N_f)

/-- Source: crow_kimura1970, ch. 3; wright1938. -/
noncomputable def haplodiploidCoalRate (N_f N_m : ℝ) : ℝ :=
  ∑ i : Fin 3, haplodiploidStationary i * haplodiploidCoalProb N_f N_m i

/-- Source: crow_kimura1970, ch. 3; wright1938. -/
noncomputable def haplodiploidNe (N_f N_m : ℝ) : ℝ :=
  9 * N_f * N_m / (2 * N_f + 4 * N_m)

/-- Source: crow_kimura1970, ch. 3; wright1938. -/
theorem haplodiploidStationary_sum_one :
    (∑ i : Fin 3, haplodiploidStationary i) = 1 := by
  rw [Fin.sum_univ_three]
  norm_num [haplodiploidStationary]

/-- Source: crow_kimura1970, ch. 3; wright1938. -/
theorem haplodiploidStationary_invariant (j : Fin 3) :
    (∑ i : Fin 3, haplodiploidStationary i * haplodiploidTransition i j) =
      haplodiploidStationary j := by
  fin_cases j <;> rw [Fin.sum_univ_three] <;>
    norm_num [haplodiploidStationary, haplodiploidTransition]

/-- Source: crow_kimura1970, ch. 3; wright1938. -/
theorem haplodiploidStationary_unique (π : Fin 3 → ℝ)
    (hsum : (∑ i : Fin 3, π i) = 1)
    (hinv : ∀ j : Fin 3, (∑ i : Fin 3, π i * haplodiploidTransition i j) = π j) :
    π = haplodiploidStationary := by
  have h0 := hinv 0
  have h1 := hinv 1
  have h2 := hinv 2
  rw [Fin.sum_univ_three] at hsum h0 h1 h2
  simp only [haplodiploidTransition] at h0 h1 h2
  funext i
  fin_cases i
  · change π 0 = 4 / 9; linarith
  · change π 1 = 4 / 9; linarith
  · change π 2 = 1 / 9; linarith

/-- Source: crow_kimura1970, ch. 3; wright1938. -/
theorem haplodiploidCoalRate_eq {N_f N_m : ℝ} (hf : N_f ≠ 0) (hm : N_m ≠ 0) :
    haplodiploidCoalRate N_f N_m = 2 / (9 * N_f) + 1 / (9 * N_m) ∧
      haplodiploidCoalRate N_f N_m = (2 * N_m + N_f) / (9 * N_f * N_m) := by
  unfold haplodiploidCoalRate
  rw [Fin.sum_univ_three]
  simp only [haplodiploidStationary, haplodiploidCoalProb]
  constructor <;> · field_simp [hf, hm]; ring

/-- Source: crow_kimura1970, ch. 3; wright1938. -/
theorem haplodiploidNe_from_coalRate {N_f N_m : ℝ} (hf : 0 < N_f) (hm : 0 < N_m) :
    haplodiploidCoalRate N_f N_m = 1 / (2 * haplodiploidNe N_f N_m) := by
  rw [(haplodiploidCoalRate_eq (ne_of_gt hf) (ne_of_gt hm)).2]
  unfold haplodiploidNe
  have hden : 2 * N_f + 4 * N_m ≠ 0 := by positivity
  field_simp [ne_of_gt hf, ne_of_gt hm, hden]
  ring

/-- Source: crow_kimura1970, ch. 3; wright1938. -/
noncomputable def haplodiploidWeightedFreq (p_f p_m : ℝ) : ℝ :=
  (2 / 3) * p_f + (1 / 3) * p_m

/-- Source: crow_kimura1970, ch. 3; wright1938. -/
theorem haplodiploid_martingale_step (p_f p_m : ℝ) :
    haplodiploidWeightedFreq ((p_f + p_m) / 2) p_f = haplodiploidWeightedFreq p_f p_m := by
  unfold haplodiploidWeightedFreq
  ring

/-- Source: crow_kimura1970, ch. 3; wright1938. -/
theorem haplodiploid_drift_variance_eq {N_f N_m p : ℝ} (hf : 0 < N_f) (hm : 0 < N_m) :
    (2 / 3 : ℝ) ^ 2 * (p * (1 - p) / (2 * N_f)) +
        (1 / 3 : ℝ) ^ 2 * (p * (1 - p) / N_m) =
      p * (1 - p) / (2 * haplodiploidNe N_f N_m) := by
  unfold haplodiploidNe
  have hden : 2 * N_f + 4 * N_m ≠ 0 := by positivity
  field_simp [ne_of_gt hf, ne_of_gt hm, hden]
  ring

/-- Source: crow_kimura1970, ch. 3; wright1938. -/
theorem haplodiploidNe_equal_sexes {N : ℝ} (hN : N ≠ 0) :
    haplodiploidNe N N = (3 / 2) * N ∧ haplodiploidNe N N = (3 / 4) * (N + N) := by
  unfold haplodiploidNe
  constructor <;> · field_simp [hN]; ring

/-- Source: crow_kimura1970, ch. 3; wright1938. -/
theorem haplodiploidNe_bottlenecks {N_f N_m : ℝ} (hf : 0 < N_f) (hm : 0 < N_m) :
    haplodiploidNe N_f N_m < (9 / 2) * N_m ∧ haplodiploidNe N_f N_m < (9 / 4) * N_f := by
  unfold haplodiploidNe
  have hden : 0 < 2 * N_f + 4 * N_m := by positivity
  constructor
  · rw [div_lt_iff₀ hden]; nlinarith
  · rw [div_lt_iff₀ hden]; nlinarith

end PolyploidyAndHaplodiploidy

section ChromosomalInversionInvasion

/-- Source: kirkpatrick_barton2006. -/
noncomputable def invMultiplier (m w_opt w_bar : ℝ) : ℝ :=
  (1 - m) * w_opt / w_bar

/-- Source: kirkpatrick_barton2006. -/
def twoLocusMeanFit (s x₂ x₁ x₀ : ℝ) : ℝ :=
  x₂ + 2 * (1 - s) * x₁ + (1 - s) ^ 2 * x₀

/-- Source: kirkpatrick_barton2006. -/
noncomputable def twoLocusPostSelLD (s x₂ x₁ x₀ : ℝ) : ℝ :=
  (1 - s) ^ 2 / twoLocusMeanFit s x₂ x₁ x₀ ^ 2 * (x₂ * x₀ - x₁ ^ 2)

/-- Source: kirkpatrick_barton2006. -/
structure TwoLocusSymmEq (s m r : ℝ) where
  x₂ : ℝ
  x₁ : ℝ
  x₀ : ℝ
  hx₂_pos : 0 < x₂
  hx₁_nonneg : 0 ≤ x₁
  hx₀_nonneg : 0 ≤ x₀
  hsum : x₂ + 2 * x₁ + x₀ = 1
  hw_pos : 0 < twoLocusMeanFit s x₂ x₁ x₀
  heq₂ : x₂ = (1 - m) * (x₂ / twoLocusMeanFit s x₂ x₁ x₀ - r * twoLocusPostSelLD s x₂ x₁ x₀)
  heq₁ : x₁ = (1 - m) * ((1 - s) * x₁ / twoLocusMeanFit s x₂ x₁ x₀ +
    r * twoLocusPostSelLD s x₂ x₁ x₀)
  heq₀ : x₀ = (1 - m) * ((1 - s) ^ 2 * x₀ / twoLocusMeanFit s x₂ x₁ x₀ -
    r * twoLocusPostSelLD s x₂ x₁ x₀) + m

/-- Source: kirkpatrick_barton2006. -/
theorem twoLocus_invMultiplier_eq {s m r : ℝ} (E : TwoLocusSymmEq s m r) :
    invMultiplier m 1 (twoLocusMeanFit s E.x₂ E.x₁ E.x₀) =
      1 + (1 - m) * r * twoLocusPostSelLD s E.x₂ E.x₁ E.x₀ / E.x₂ := by
  unfold invMultiplier
  have hx₂ : E.x₂ ≠ 0 := ne_of_gt E.hx₂_pos
  have hw : twoLocusMeanFit s E.x₂ E.x₁ E.x₀ ≠ 0 := ne_of_gt E.hw_pos
  have h := E.heq₂
  field_simp [hx₂, hw] at h ⊢
  linarith

/-- Source: kirkpatrick_barton2006. -/
theorem twoLocus_invMultiplier_zero_recomb {s m : ℝ} (E : TwoLocusSymmEq s m 0) :
    invMultiplier m 1 (twoLocusMeanFit s E.x₂ E.x₁ E.x₀) = 1 := by
  rw [twoLocus_invMultiplier_eq]
  simp

/-- Source: kirkpatrick_barton2006. -/
theorem twoLocus_postSelLD_pos {s m r : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hm0 : 0 < m) (hm1 : m < 1) (hr0 : 0 < r) (E : TwoLocusSymmEq s m r) :
    0 < twoLocusPostSelLD s E.x₂ E.x₁ E.x₀ := by
  by_contra hle
  push Not at hle
  have h1m : 0 < 1 - m := sub_pos.mpr hm1
  have hw := E.hw_pos
  have hmul_le : (1 - m) * r * twoLocusPostSelLD s E.x₂ E.x₁ E.x₀ ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (le_of_lt h1m) (le_of_lt hr0)) hle
  have hinv_le : (1 - m) / twoLocusMeanFit s E.x₂ E.x₁ E.x₀ ≤ 1 := by
    have h := twoLocus_invMultiplier_eq E
    unfold invMultiplier at h
    rw [mul_one] at h
    have hdiv : (1 - m) * r * twoLocusPostSelLD s E.x₂ E.x₁ E.x₀ / E.x₂ ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg hmul_le (le_of_lt E.hx₂_pos)
    linarith
  have hx₁_zero : E.x₁ = 0 := by
    have h1 : E.x₁ ≤ (1 - m) * ((1 - s) * E.x₁ / twoLocusMeanFit s E.x₂ E.x₁ E.x₀) := by
      have := E.heq₁
      nlinarith
    have h2 : (1 - m) * ((1 - s) * E.x₁ / twoLocusMeanFit s E.x₂ E.x₁ E.x₀) =
        ((1 - m) / twoLocusMeanFit s E.x₂ E.x₁ E.x₀) * ((1 - s) * E.x₁) := by ring
    rw [h2] at h1
    have h3 : ((1 - m) / twoLocusMeanFit s E.x₂ E.x₁ E.x₀) * ((1 - s) * E.x₁) ≤
        1 * ((1 - s) * E.x₁) :=
      mul_le_mul_of_nonneg_right hinv_le (mul_nonneg (by linarith) E.hx₁_nonneg)
    nlinarith [E.hx₁_nonneg]
  have hx₀_pos : 0 < E.x₀ := by
    have hterm : 0 ≤ (1 - m) * ((1 - s) ^ 2 * E.x₀ / twoLocusMeanFit s E.x₂ E.x₁ E.x₀) :=
      mul_nonneg (le_of_lt h1m)
        (div_nonneg (mul_nonneg (sq_nonneg _) E.hx₀_nonneg) (le_of_lt hw))
    have := E.heq₀
    nlinarith
  have hDpos : 0 < twoLocusPostSelLD s E.x₂ E.x₁ E.x₀ := by
    unfold twoLocusPostSelLD
    have h1s : 0 < (1 - s) ^ 2 := sq_pos_of_pos (sub_pos.mpr hs1)
    have hprod : 0 < E.x₂ * E.x₀ - E.x₁ ^ 2 := by
      rw [hx₁_zero]
      nlinarith [mul_pos E.hx₂_pos hx₀_pos]
    exact mul_pos (div_pos h1s (sq_pos_of_pos hw)) hprod
  linarith

/-- Source: kirkpatrick_barton2006. -/
theorem twoLocus_invMultiplier_gt_one {s m r : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hm0 : 0 < m) (hm1 : m < 1) (hr0 : 0 < r) (E : TwoLocusSymmEq s m r) :
    1 < invMultiplier m 1 (twoLocusMeanFit s E.x₂ E.x₁ E.x₀) := by
  rw [twoLocus_invMultiplier_eq]
  have hD := twoLocus_postSelLD_pos hs0 hs1 hm0 hm1 hr0 E
  have hpos : 0 < (1 - m) * r * twoLocusPostSelLD s E.x₂ E.x₁ E.x₀ / E.x₂ :=
    div_pos (mul_pos (mul_pos (sub_pos.mpr hm1) hr0) hD) E.hx₂_pos
  linarith

private theorem twoLocus_symmEq_of_root {s m r L : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hm0 : 0 < m) (hms : m < s) (hr0 : 0 < r)
    (hL_gt1 : 1 < L) (hL_lt : L < 1 / (1 - s))
    (hFL :
      let αL := (L - 1) / (1 - (1 - s) * L)
      let X₂ := ((1 - m) / L - (1 - s) ^ 2) * (1 - (1 - s) * L) / (s ^ 2 * (1 + (1 - s) * L))
      let X₀ := 1 - X₂ - 2 * (αL * X₂)
      r * (1 - s) ^ 2 * L ^ 2 * (X₀ - αL ^ 2 * X₂) - (1 - m) * (L - 1) = 0) :
    ∃ E : TwoLocusSymmEq s m r, 1 < invMultiplier m 1 (twoLocusMeanFit s E.x₂ E.x₁ E.x₀) := by
  have hm1 : m < 1 := lt_trans hms hs1
  have h1s : 0 < 1 - s := sub_pos.mpr hs1
  have h1m : 0 < 1 - m := sub_pos.mpr hm1
  have h1sL : 0 < 1 - (1 - s) * L := by
    have := (lt_div_iff₀ h1s).mp hL_lt
    linarith
  have hL_pos : 0 < L := by linarith
  set A : ℝ := (L - 1) / (1 - (1 - s) * L)
  set X₂ : ℝ := ((1 - m) / L - (1 - s) ^ 2) * (1 - (1 - s) * L) / (s ^ 2 * (1 + (1 - s) * L))
  set X₁ : ℝ := A * X₂
  set X₀ : ℝ := 1 - X₂ - 2 * X₁
  have hA_pos : 0 < A := div_pos (sub_pos.mpr hL_gt1) h1sL
  have hX₂_pos : 0 < X₂ := by
    dsimp only [X₂]
    have hnum1 : 0 < (1 - m) / L - (1 - s) ^ 2 := by
      have h1 : (1 - m) * (1 - s) < (1 - m) / L := by
        rw [lt_div_iff₀ hL_pos]
        have : (1 - s) * L < 1 := by linarith
        nlinarith
      nlinarith
    have hden : 0 < s ^ 2 * (1 + (1 - s) * L) := by
      have : 0 < 1 + (1 - s) * L := by nlinarith
      positivity
    exact div_pos (mul_pos hnum1 h1sL) hden
  have hX₁_pos : 0 < X₁ := mul_pos hA_pos hX₂_pos
  have hFL' : r * (1 - s) ^ 2 * L ^ 2 * (X₀ - A ^ 2 * X₂) = (1 - m) * (L - 1) := by
    dsimp only at hFL
    linarith
  have hX₀_pos : 0 < X₀ := by
    have hdiff : X₀ - A ^ 2 * X₂ = (1 - m) * (L - 1) / (r * (1 - s) ^ 2 * L ^ 2) := by
      rw [eq_div_iff (by positivity)]
      linarith
    have hpos : 0 < (1 - m) * (L - 1) / (r * (1 - s) ^ 2 * L ^ 2) := by positivity
    have hpos2 : 0 < A ^ 2 * X₂ := by positivity
    linarith
  have hsum : X₂ + 2 * X₁ + X₀ = 1 := by dsimp only [X₀]; ring
  have hA_eq : A * (1 - (1 - s) * L) = L - 1 := div_mul_cancel₀ _ (ne_of_gt h1sL)
  have hX₂_eq : X₂ * (s ^ 2 * (1 + (1 - s) * L)) =
      ((1 - m) / L - (1 - s) ^ 2) * (1 - (1 - s) * L) := by
    have hden : s ^ 2 * (1 + (1 - s) * L) ≠ 0 := by
      have : 0 < 1 + (1 - s) * L := by nlinarith
      positivity
    exact div_mul_cancel₀ _ hden
  have hw_eq : twoLocusMeanFit s X₂ X₁ X₀ = (1 - m) / L := by
    unfold twoLocusMeanFit
    have h1 : (X₂ + 2 * (1 - s) * X₁ + (1 - s) ^ 2 * X₀) - (1 - s) ^ 2 =
        s * (2 - s + 2 * (1 - s) * A) * X₂ := by
      dsimp only [X₀, X₁]; ring
    have h2 : (2 - s + 2 * (1 - s) * A) * (1 - (1 - s) * L) = s * (1 + (1 - s) * L) := by
      calc
        (2 - s + 2 * (1 - s) * A) * (1 - (1 - s) * L)
          = (2 - s) * (1 - (1 - s) * L) + 2 * (1 - s) * (A * (1 - (1 - s) * L)) := by ring
        _ = (2 - s) * (1 - (1 - s) * L) + 2 * (1 - s) * (L - 1) := by rw [hA_eq]
        _ = s * (1 + (1 - s) * L) := by ring
    have h3 : s * (2 - s + 2 * (1 - s) * A) * X₂ * (1 - (1 - s) * L) =
        ((1 - m) / L - (1 - s) ^ 2) * (1 - (1 - s) * L) := by
      calc
        s * (2 - s + 2 * (1 - s) * A) * X₂ * (1 - (1 - s) * L)
          = s * ((2 - s + 2 * (1 - s) * A) * (1 - (1 - s) * L)) * X₂ := by ring
        _ = s * (s * (1 + (1 - s) * L)) * X₂ := by rw [h2]
        _ = X₂ * (s ^ 2 * (1 + (1 - s) * L)) := by ring
        _ = ((1 - m) / L - (1 - s) ^ 2) * (1 - (1 - s) * L) := hX₂_eq
    have h4 : s * (2 - s + 2 * (1 - s) * A) * X₂ = (1 - m) / L - (1 - s) ^ 2 :=
      mul_right_cancel₀ (ne_of_gt h1sL) h3
    linarith
  have hw_pos : 0 < twoLocusMeanFit s X₂ X₁ X₀ := by
    rw [hw_eq]
    exact div_pos h1m hL_pos
  have hLD_eq : r * (1 - m) * twoLocusPostSelLD s X₂ X₁ X₀ = (L - 1) * X₂ := by
    unfold twoLocusPostSelLD
    rw [hw_eq]
    have hD : X₂ * X₀ - X₁ ^ 2 = X₂ * (X₀ - A ^ 2 * X₂) := by dsimp only [X₁]; ring
    rw [hD]
    have h1 : r * (1 - m) * ((1 - s) ^ 2 / ((1 - m) / L) ^ 2 * (X₂ * (X₀ - A ^ 2 * X₂))) =
        (r * (1 - s) ^ 2 * L ^ 2 * (X₀ - A ^ 2 * X₂)) * X₂ / (1 - m) := by
      field_simp [ne_of_gt h1m, ne_of_gt hL_pos]
    rw [h1, hFL']
    field_simp [ne_of_gt h1m]
  have heq₂ : X₂ = (1 - m) * (X₂ / twoLocusMeanFit s X₂ X₁ X₀ -
      r * twoLocusPostSelLD s X₂ X₁ X₀) := by
    rw [hw_eq]
    have h1 : (1 - m) * (X₂ / ((1 - m) / L)) = L * X₂ := by
      field_simp [ne_of_gt h1m, ne_of_gt hL_pos]
    linarith
  have heq₁ : X₁ = (1 - m) * ((1 - s) * X₁ / twoLocusMeanFit s X₂ X₁ X₀ +
      r * twoLocusPostSelLD s X₂ X₁ X₀) := by
    rw [hw_eq]
    have h1 : (1 - m) * ((1 - s) * X₁ / ((1 - m) / L)) = (1 - s) * L * X₁ := by
      field_simp [ne_of_gt h1m, ne_of_gt hL_pos]
    have h2 : (1 - (1 - s) * L) * X₁ = (L - 1) * X₂ := by
      dsimp only [X₁]
      calc
        (1 - (1 - s) * L) * (A * X₂) = (A * (1 - (1 - s) * L)) * X₂ := by ring
        _ = (L - 1) * X₂ := by rw [hA_eq]
    linarith
  have heq₀ : X₀ = (1 - m) * ((1 - s) ^ 2 * X₀ / twoLocusMeanFit s X₂ X₁ X₀ -
      r * twoLocusPostSelLD s X₂ X₁ X₀) + m := by
    have htot : (X₂ / twoLocusMeanFit s X₂ X₁ X₀) +
        2 * ((1 - s) * X₁ / twoLocusMeanFit s X₂ X₁ X₀) +
        ((1 - s) ^ 2 * X₀ / twoLocusMeanFit s X₂ X₁ X₀) = 1 := by
      unfold twoLocusMeanFit at hw_pos ⊢
      field_simp [ne_of_gt hw_pos]
    have htot' : (1 - m) * (X₂ / twoLocusMeanFit s X₂ X₁ X₀ +
        2 * ((1 - s) * X₁ / twoLocusMeanFit s X₂ X₁ X₀) +
        (1 - s) ^ 2 * X₀ / twoLocusMeanFit s X₂ X₁ X₀) = 1 - m := by
      rw [htot, mul_one]
    linarith [hsum, heq₂, heq₁, htot']
  refine ⟨⟨X₂, X₁, X₀, hX₂_pos, le_of_lt hX₁_pos, le_of_lt hX₀_pos, hsum,
    hw_pos, heq₂, heq₁, heq₀⟩, ?_⟩
  exact twoLocus_invMultiplier_gt_one hs0 hs1 hm0 hm1 hr0 _

/-- Source: kirkpatrick_barton2006. -/
theorem twoLocus_symmEq_exists {s m r : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hm0 : 0 < m) (hms : m < s) (hr0 : 0 < r) :
    ∃ E : TwoLocusSymmEq s m r, 1 < invMultiplier m 1 (twoLocusMeanFit s E.x₂ E.x₁ E.x₀) := by
  have hm1 : m < 1 := lt_trans hms hs1
  have h1s : 0 < 1 - s := sub_pos.mpr hs1
  have h1m : 0 < 1 - m := sub_pos.mpr hm1
  let α : ℝ → ℝ := fun L => (L - 1) / (1 - (1 - s) * L)
  let x₂f : ℝ → ℝ := fun L =>
    ((1 - m) / L - (1 - s) ^ 2) * (1 - (1 - s) * L) / (s ^ 2 * (1 + (1 - s) * L))
  let x₁f : ℝ → ℝ := fun L => α L * x₂f L
  let x₀f : ℝ → ℝ := fun L => 1 - x₂f L - 2 * x₁f L
  let F : ℝ → ℝ := fun L =>
    r * (1 - s) ^ 2 * L ^ 2 * (x₀f L - α L ^ 2 * x₂f L) - (1 - m) * (L - 1)
  have hF1 : 0 < F 1 := by
    have hα1 : α 1 = 0 := by dsimp only [α]; simp
    have hx₂1 : x₂f 1 = (1 - m - (1 - s) ^ 2) / (s * (2 - s)) := by
      dsimp only [x₂f]
      field_simp [ne_of_gt hs0, show (2 - s : ℝ) ≠ 0 by linarith]
      ring
    have hx₀1 : x₀f 1 = m / (s * (2 - s)) := by
      dsimp only [x₀f, x₁f]
      rw [hα1, zero_mul, hx₂1]
      field_simp [ne_of_gt hs0, show (2 - s : ℝ) ≠ 0 by linarith]
      ring
    dsimp only [F]
    rw [hα1, hx₀1]
    have hpos : 0 < m / (s * (2 - s)) := div_pos hm0 (mul_pos hs0 (by linarith))
    have hpos2 : 0 < r * (1 - s) ^ 2 * 1 ^ 2 * (m / (s * (2 - s))) := by positivity
    linarith
  have hL_hi : ∃ L₁ : ℝ, 1 < L₁ ∧ L₁ < 1 / (1 - s) ∧ F L₁ < 0 := by
    set c : ℝ := (s - m) * (1 - s) / (2 * s ^ 2)
    have hc : 0 < c := div_pos (mul_pos (sub_pos.mpr hms) h1s) (by positivity)
    let u₀ : ℝ := min (s / 2) (c * (s / (2 * (1 - s))) ^ 2 / 4)
    have hu₀_pos : 0 < u₀ := lt_min (by linarith) (by positivity)
    have hu₀_lt : u₀ < s := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    set L₁ : ℝ := (1 - u₀) / (1 - s)
    have hL₁_gt : 1 < L₁ := by
      dsimp only [L₁]
      rw [one_lt_div h1s]
      linarith
    have hL₁_lt : L₁ < 1 / (1 - s) := by
      dsimp only [L₁]
      exact div_lt_div_of_pos_right (by linarith) h1s
    have h1sL : 1 - (1 - s) * L₁ = u₀ := by
      dsimp only [L₁]
      field_simp [ne_of_gt h1s]
      ring
    have hL₁_sub : s / (2 * (1 - s)) ≤ L₁ - 1 := by
      dsimp only [L₁]
      have hu_half : u₀ ≤ s / 2 := min_le_left _ _
      rw [show (1 - u₀) / (1 - s) - 1 = (s - u₀) / (1 - s) by
        field_simp [ne_of_gt h1s]; ring]
      rw [div_le_div_iff₀ (by linarith) h1s]
      nlinarith
    have hx₂_lo : c * u₀ ≤ x₂f L₁ := by
      dsimp only [x₂f]
      rw [h1sL]
      have h1 : (1 - m) * (1 - s) < (1 - m) / L₁ := by
        rw [lt_div_iff₀ (by linarith)]
        have : (1 - s) * L₁ < 1 := by linarith
        nlinarith
      have h2 : (s - m) * (1 - s) ≤ (1 - m) / L₁ - (1 - s) ^ 2 := by nlinarith
      have h3 : 1 + (1 - s) * L₁ ≤ 2 := by linarith
      have hden_pos : 0 < s ^ 2 * (1 + (1 - s) * L₁) := by
        have : 0 < 1 + (1 - s) * L₁ := by nlinarith
        positivity
      calc
        c * u₀ = ((s - m) * (1 - s)) * u₀ / (2 * s ^ 2) := by dsimp only [c]; ring
        _ ≤ ((1 - m) / L₁ - (1 - s) ^ 2) * u₀ / (2 * s ^ 2) := by
          gcongr
        _ ≤ ((1 - m) / L₁ - (1 - s) ^ 2) * u₀ / (s ^ 2 * (1 + (1 - s) * L₁)) := by
          have hnum_nn : 0 ≤ (1 - m) / L₁ - (1 - s) ^ 2 :=
            le_trans (mul_nonneg (le_of_lt (sub_pos.mpr hms)) (le_of_lt h1s)) h2
          refine div_le_div_of_nonneg_left (mul_nonneg hnum_nn (le_of_lt hu₀_pos))
            hden_pos (by nlinarith)
    have hx₀_le : x₀f L₁ ≤ 1 := by
      dsimp only [x₀f, x₁f, α]
      have hx₂_pos : 0 ≤ x₂f L₁ := le_trans (by positivity) hx₂_lo
      have hα_pos : 0 ≤ (L₁ - 1) / (1 - (1 - s) * L₁) :=
        div_nonneg (by linarith) (by linarith)
      nlinarith
    have hα_lo : (s / (2 * (1 - s))) / u₀ ≤ α L₁ := by
      dsimp only [α]
      rw [h1sL]
      exact div_le_div_of_nonneg_right hL₁_sub (le_of_lt hu₀_pos)
    have hprod_lo : 4 ≤ α L₁ ^ 2 * x₂f L₁ := by
      have h1 : ((s / (2 * (1 - s))) / u₀) ^ 2 ≤ α L₁ ^ 2 :=
        pow_le_pow_left₀ (by positivity) hα_lo 2
      have h2 : ((s / (2 * (1 - s))) / u₀) ^ 2 * (c * u₀) ≤ α L₁ ^ 2 * x₂f L₁ :=
        mul_le_mul h1 hx₂_lo (by positivity) (sq_nonneg _)
      have h3 : ((s / (2 * (1 - s))) / u₀) ^ 2 * (c * u₀) =
          c * (s / (2 * (1 - s))) ^ 2 / u₀ := by
        field_simp [ne_of_gt hu₀_pos]
      rw [h3] at h2
      have h4 : 4 ≤ c * (s / (2 * (1 - s))) ^ 2 / u₀ := by
        rw [le_div_iff₀ hu₀_pos]
        have := min_le_right (s / 2) (c * (s / (2 * (1 - s))) ^ 2 / 4)
        linarith
      linarith
    refine ⟨L₁, hL₁_gt, hL₁_lt, ?_⟩
    dsimp only [F]
    have hneg1 : x₀f L₁ - α L₁ ^ 2 * x₂f L₁ < 0 := by linarith
    have hpos_coef : 0 < r * (1 - s) ^ 2 * L₁ ^ 2 := by positivity
    have hneg2 : 0 < (1 - m) * (L₁ - 1) := mul_pos h1m (by linarith)
    nlinarith [mul_neg_of_pos_of_neg hpos_coef hneg1]
  rcases hL_hi with ⟨L₁, hL₁_gt, hL₁_lt, hFL₁⟩
  have hFcont : ContinuousOn F (Set.Icc 1 L₁) := by
    refine continuousOn_of_forall_continuousAt fun L hL => ?_
    have hL_pos : 0 < L := by linarith [hL.1]
    have h1sL_pos : 0 < 1 - (1 - s) * L := by
      have : L < 1 / (1 - s) := lt_of_le_of_lt hL.2 hL₁_lt
      have := (lt_div_iff₀ h1s).mp this
      linarith
    have hden_pos : 0 < s ^ 2 * (1 + (1 - s) * L) := by
      have : 0 < 1 + (1 - s) * L := by nlinarith
      positivity
    have hαc : ContinuousAt α L :=
      (continuousAt_id.sub continuousAt_const).div
        (continuousAt_const.sub (continuousAt_const.mul continuousAt_id)) (ne_of_gt h1sL_pos)
    have hx₂c : ContinuousAt x₂f L :=
      (((continuousAt_const.div continuousAt_id (ne_of_gt hL_pos)).sub continuousAt_const).mul
        (continuousAt_const.sub (continuousAt_const.mul continuousAt_id))).div
        (continuousAt_const.mul (continuousAt_const.add (continuousAt_const.mul continuousAt_id)))
        (ne_of_gt hden_pos)
    have hx₁c : ContinuousAt x₁f L := hαc.mul hx₂c
    have hx₀c : ContinuousAt x₀f L :=
      (continuousAt_const.sub hx₂c).sub (continuousAt_const.mul hx₁c)
    exact ((continuousAt_const.mul (continuousAt_id.pow 2)).mul
      (hx₀c.sub ((hαc.pow 2).mul hx₂c))).sub
      (continuousAt_const.mul (continuousAt_id.sub continuousAt_const))
  have hmem : (0 : ℝ) ∈ Set.Icc (F L₁) (F 1) := ⟨le_of_lt hFL₁, le_of_lt hF1⟩
  obtain ⟨L, hL_mem, hFL⟩ := intermediate_value_Icc' (le_of_lt hL₁_gt) hFcont hmem
  have hL_gt1 : 1 < L := by
    refine lt_of_le_of_ne hL_mem.1 ?_
    intro h
    rw [← h] at hFL
    linarith
  have hL_lt : L < 1 / (1 - s) := lt_of_le_of_lt hL_mem.2 hL₁_lt
  exact twoLocus_symmEq_of_root hs0 hs1 hm0 hms hr0 hL_gt1 hL_lt hFL

/-- Source: kirkpatrick_barton2006. -/
theorem multilocus_unlinked_invMultiplier {n : ℕ} (hn : 2 ≤ n) {m : ℝ}
    (hm0 : 0 < m) (hm1 : m < 1) :
    invMultiplier m 1 ((1 - m) ^ n) = ((1 - m) ^ (n - 1))⁻¹ ∧
      1 + ((n - 1 : ℕ) : ℝ) * m < invMultiplier m 1 ((1 - m) ^ n) ∧
      1 < invMultiplier m 1 ((1 - m) ^ n) := by
  have h1m : 0 < 1 - m := sub_pos.mpr hm1
  have hpow : (1 - m) ^ n = (1 - m) * (1 - m) ^ (n - 1) := by
    cases n with
    | zero => omega
    | succ k => simp [pow_succ']
  have heq : invMultiplier m 1 ((1 - m) ^ n) = ((1 - m) ^ (n - 1))⁻¹ := by
    unfold invMultiplier
    rw [mul_one, hpow]
    field_simp [ne_of_gt h1m, ne_of_gt (pow_pos h1m (n - 1))]
  have hprod_lt : ∀ k : ℕ, 1 ≤ k → (1 + (k : ℝ) * m) * (1 - m) ^ k < 1 := by
    intro k hk
    induction k with
    | zero => omega
    | succ j ih =>
      rcases Nat.eq_zero_or_pos j with rfl | hj
      · rw [Nat.cast_one, one_mul, pow_one]
        nlinarith [sq_pos_of_pos hm0]
      · have ih' := ih hj
        rw [pow_succ']
        have hstep : (1 + ((j + 1 : ℕ) : ℝ) * m) * (1 - m) < 1 + (j : ℝ) * m := by
          push_cast
          have hjm : 0 < (j : ℝ) * m := mul_pos (Nat.cast_pos.mpr hj) hm0
          nlinarith [sq_pos_of_pos hm0]
        calc
          (1 + ((j + 1 : ℕ) : ℝ) * m) * ((1 - m) * (1 - m) ^ j)
            = ((1 + ((j + 1 : ℕ) : ℝ) * m) * (1 - m)) * (1 - m) ^ j := by ring
          _ < (1 + (j : ℝ) * m) * (1 - m) ^ j :=
              mul_lt_mul_of_pos_right hstep (pow_pos h1m j)
          _ < 1 := ih'
  have hgt : 1 + ((n - 1 : ℕ) : ℝ) * m < ((1 - m) ^ (n - 1))⁻¹ := by
    rw [lt_inv_comm₀ (by positivity) (pow_pos h1m (n - 1)), inv_eq_one_div,
      lt_div_iff₀ (by positivity)]
    have h1 := hprod_lt (n - 1) (by omega)
    linarith
  have hgt1 : 1 < ((1 - m) ^ (n - 1))⁻¹ := by
    have hpos : 0 < ((n - 1 : ℕ) : ℝ) * m :=
      mul_pos (Nat.cast_pos.mpr (by omega)) hm0
    linarith
  exact ⟨heq, heq ▸ hgt, heq ▸ hgt1⟩

end ChromosomalInversionInvasion

section CockerhamOrthogonalDecomposition

/-- Source: cockerham1954; kempthorne1954. -/
def hwWeight (p : ℝ) : Fin 3 → ℝ
  | 0 => (1 - p) ^ 2
  | 1 => 2 * p * (1 - p)
  | 2 => p ^ 2

/-- Source: cockerham1954; kempthorne1954. -/
def hwProdWeight (pA pB : ℝ) (g : Fin 3 × Fin 3) : ℝ :=
  hwWeight pA g.1 * hwWeight pB g.2

/-- Source: cockerham1954; kempthorne1954. -/
def cockerhamSingleBasis (p : ℝ) : Fin 3 → Fin 3 → ℝ
  | 0, _ => 1
  | 1, 0 => -2 * p
  | 1, 1 => 1 - 2 * p
  | 1, 2 => 2 * (1 - p)
  | 2, 0 => -2 * p ^ 2
  | 2, 1 => 2 * p * (1 - p)
  | 2, 2 => -2 * (1 - p) ^ 2

/-- Source: cockerham1954; kempthorne1954. -/
def cockerhamSingleNormSq (p : ℝ) : Fin 3 → ℝ
  | 0 => 1
  | 1 => 2 * p * (1 - p)
  | 2 => 4 * p ^ 2 * (1 - p) ^ 2

/-- Source: cockerham1954; kempthorne1954. -/
def cockerhamBasis (pA pB : ℝ) (a : Fin 3 × Fin 3) (g : Fin 3 × Fin 3) : ℝ :=
  cockerhamSingleBasis pA a.1 g.1 * cockerhamSingleBasis pB a.2 g.2

/-- Source: cockerham1954; kempthorne1954. -/
def cockerhamNormSq (pA pB : ℝ) (a : Fin 3 × Fin 3) : ℝ :=
  cockerhamSingleNormSq pA a.1 * cockerhamSingleNormSq pB a.2

/-- Source: cockerham1954; kempthorne1954. -/
def cockerhamInner (pA pB : ℝ) (f g : Fin 3 × Fin 3 → ℝ) : ℝ :=
  ∑ x : Fin 3 × Fin 3, hwProdWeight pA pB x * f x * g x

/-- Source: cockerham1954; kempthorne1954. -/
theorem hwWeight_sum_one (p : ℝ) : (∑ i : Fin 3, hwWeight p i) = 1 := by
  rw [Fin.sum_univ_three]
  simp only [hwWeight]
  ring

/-- Source: cockerham1954; kempthorne1954. -/
theorem hwProdWeight_sum_one (pA pB : ℝ) :
    (∑ g : Fin 3 × Fin 3, hwProdWeight pA pB g) = 1 := by
  unfold hwProdWeight
  rw [Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum, hwWeight_sum_one, mul_one]
  exact hwWeight_sum_one pA

/-- Source: cockerham1954; kempthorne1954. -/
theorem cockerhamSingleBasis_orthogonal (p : ℝ) (a b : Fin 3) :
    (∑ i : Fin 3, hwWeight p i * cockerhamSingleBasis p a i * cockerhamSingleBasis p b i) =
      if a = b then cockerhamSingleNormSq p a else 0 := by
  fin_cases a <;> fin_cases b <;> rw [Fin.sum_univ_three] <;>
    simp [hwWeight, cockerhamSingleBasis, cockerhamSingleNormSq] <;> ring

/-- Source: cockerham1954; kempthorne1954. -/
theorem cockerhamBasis_orthogonal (pA pB : ℝ) (a b : Fin 3 × Fin 3) :
    cockerhamInner pA pB (cockerhamBasis pA pB a) (cockerhamBasis pA pB b) =
      if a = b then cockerhamNormSq pA pB a else 0 := by
  unfold cockerhamInner cockerhamBasis hwProdWeight cockerhamNormSq
  rw [Fintype.sum_prod_type]
  have hfactor :
      (∑ i : Fin 3, ∑ j : Fin 3,
        hwWeight pA i * hwWeight pB j *
          (cockerhamSingleBasis pA a.1 i * cockerhamSingleBasis pB a.2 j) *
          (cockerhamSingleBasis pA b.1 i * cockerhamSingleBasis pB b.2 j)) =
      (∑ i : Fin 3,
        hwWeight pA i * cockerhamSingleBasis pA a.1 i * cockerhamSingleBasis pA b.1 i) *
      (∑ j : Fin 3,
        hwWeight pB j * cockerhamSingleBasis pB a.2 j * cockerhamSingleBasis pB b.2 j) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [hfactor, cockerhamSingleBasis_orthogonal, cockerhamSingleBasis_orthogonal]
  rcases a with ⟨a₁, a₂⟩
  rcases b with ⟨b₁, b₂⟩
  by_cases h1 : a₁ = b₁ <;> by_cases h2 : a₂ = b₂ <;> simp [h1, h2]

/-- Source: cockerham1954; kempthorne1954. -/
noncomputable def cockerhamCoeff (pA pB : ℝ) (G : Fin 3 × Fin 3 → ℝ) (a : Fin 3 × Fin 3) : ℝ :=
  cockerhamInner pA pB G (cockerhamBasis pA pB a) / cockerhamNormSq pA pB a

/-- Source: cockerham1954; kempthorne1954. -/
noncomputable def cockerhamCompVar (pA pB : ℝ) (G : Fin 3 × Fin 3 → ℝ) (a : Fin 3 × Fin 3) : ℝ :=
  cockerhamCoeff pA pB G a ^ 2 * cockerhamNormSq pA pB a

/-- Source: cockerham1954; kempthorne1954. -/
noncomputable def cockerhamVA (pA pB : ℝ) (G : Fin 3 × Fin 3 → ℝ) : ℝ :=
  cockerhamCompVar pA pB G (1, 0) + cockerhamCompVar pA pB G (0, 1)

/-- Source: cockerham1954; kempthorne1954. -/
noncomputable def cockerhamVD (pA pB : ℝ) (G : Fin 3 × Fin 3 → ℝ) : ℝ :=
  cockerhamCompVar pA pB G (2, 0) + cockerhamCompVar pA pB G (0, 2)

/-- Source: cockerham1954; kempthorne1954. -/
noncomputable def cockerhamVAA (pA pB : ℝ) (G : Fin 3 × Fin 3 → ℝ) : ℝ :=
  cockerhamCompVar pA pB G (1, 1)

/-- Source: cockerham1954; kempthorne1954. -/
noncomputable def cockerhamVAD (pA pB : ℝ) (G : Fin 3 × Fin 3 → ℝ) : ℝ :=
  cockerhamCompVar pA pB G (1, 2) + cockerhamCompVar pA pB G (2, 1)

/-- Source: cockerham1954; kempthorne1954. -/
noncomputable def cockerhamVDD (pA pB : ℝ) (G : Fin 3 × Fin 3 → ℝ) : ℝ :=
  cockerhamCompVar pA pB G (2, 2)

/-- Source: cockerham1954; kempthorne1954. -/
def cockerhamMean (pA pB : ℝ) (G : Fin 3 × Fin 3 → ℝ) : ℝ :=
  ∑ x : Fin 3 × Fin 3, hwProdWeight pA pB x * G x

/-- Source: cockerham1954; kempthorne1954. -/
def cockerhamVar (pA pB : ℝ) (G : Fin 3 × Fin 3 → ℝ) : ℝ :=
  ∑ x : Fin 3 × Fin 3, hwProdWeight pA pB x * (G x - cockerhamMean pA pB G) ^ 2

private theorem cockerhamSingle_expand {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (f : Fin 3 → ℝ) (i : Fin 3) :
    (∑ a : Fin 3,
      ((∑ j : Fin 3, hwWeight p j * f j * cockerhamSingleBasis p a j) /
        cockerhamSingleNormSq p a) * cockerhamSingleBasis p a i) = f i := by
  have h1p : 1 - p ≠ 0 := ne_of_gt (sub_pos.mpr hp1)
  have hp : p ≠ 0 := ne_of_gt hp0
  fin_cases i
  · change (∑ a : Fin 3, ((∑ j : Fin 3, hwWeight p j * f j * cockerhamSingleBasis p a j) /
      cockerhamSingleNormSq p a) * cockerhamSingleBasis p a 0) = f 0
    simp only [Fin.sum_univ_three, hwWeight, cockerhamSingleBasis, cockerhamSingleNormSq]
    field_simp [hp, h1p]; ring
  · change (∑ a : Fin 3, ((∑ j : Fin 3, hwWeight p j * f j * cockerhamSingleBasis p a j) /
      cockerhamSingleNormSq p a) * cockerhamSingleBasis p a 1) = f 1
    simp only [Fin.sum_univ_three, hwWeight, cockerhamSingleBasis, cockerhamSingleNormSq]
    field_simp [hp, h1p]; ring
  · change (∑ a : Fin 3, ((∑ j : Fin 3, hwWeight p j * f j * cockerhamSingleBasis p a j) /
      cockerhamSingleNormSq p a) * cockerhamSingleBasis p a 2) = f 2
    simp only [Fin.sum_univ_three, hwWeight, cockerhamSingleBasis, cockerhamSingleNormSq]
    field_simp [hp, h1p]; ring

/-- Source: cockerham1954; kempthorne1954. -/
theorem cockerham_expansion {pA pB : ℝ} (hpA0 : 0 < pA) (hpA1 : pA < 1)
    (hpB0 : 0 < pB) (hpB1 : pB < 1) (G : Fin 3 × Fin 3 → ℝ) (x : Fin 3 × Fin 3) :
    (∑ a : Fin 3 × Fin 3, cockerhamCoeff pA pB G a * cockerhamBasis pA pB a x) = G x := by
  rcases x with ⟨i, j⟩
  unfold cockerhamCoeff cockerhamInner cockerhamBasis cockerhamNormSq hwProdWeight
  rw [Fintype.sum_prod_type]
  have hstep1 : ∀ a₁ : Fin 3,
      (∑ a₂ : Fin 3,
        ((∑ y : Fin 3 × Fin 3, hwWeight pA y.1 * hwWeight pB y.2 * G y *
          (cockerhamSingleBasis pA a₁ y.1 * cockerhamSingleBasis pB a₂ y.2)) /
          (cockerhamSingleNormSq pA a₁ * cockerhamSingleNormSq pB a₂)) *
        (cockerhamSingleBasis pA a₁ i * cockerhamSingleBasis pB a₂ j)) =
      ((∑ y₁ : Fin 3, hwWeight pA y₁ * G (y₁, j) * cockerhamSingleBasis pA a₁ y₁) /
        cockerhamSingleNormSq pA a₁) * cockerhamSingleBasis pA a₁ i := fun a₁ => by
    have hsplit : ∀ a₂ : Fin 3,
        ((∑ y : Fin 3 × Fin 3, hwWeight pA y.1 * hwWeight pB y.2 * G y *
          (cockerhamSingleBasis pA a₁ y.1 * cockerhamSingleBasis pB a₂ y.2)) /
          (cockerhamSingleNormSq pA a₁ * cockerhamSingleNormSq pB a₂)) *
        (cockerhamSingleBasis pA a₁ i * cockerhamSingleBasis pB a₂ j) =
        (cockerhamSingleBasis pA a₁ i / cockerhamSingleNormSq pA a₁) *
        ((∑ y₂ : Fin 3, hwWeight pB y₂ *
          (∑ y₁ : Fin 3, hwWeight pA y₁ * G (y₁, y₂) * cockerhamSingleBasis pA a₁ y₁) *
          cockerhamSingleBasis pB a₂ y₂) / cockerhamSingleNormSq pB a₂ *
          cockerhamSingleBasis pB a₂ j) := fun a₂ => by
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      have hre : (∑ y₂ : Fin 3, ∑ y₁ : Fin 3,
          hwWeight pA y₁ * hwWeight pB y₂ * G (y₁, y₂) *
            (cockerhamSingleBasis pA a₁ y₁ * cockerhamSingleBasis pB a₂ y₂)) =
          ∑ y₂ : Fin 3, hwWeight pB y₂ *
            (∑ y₁ : Fin 3, hwWeight pA y₁ * G (y₁, y₂) * cockerhamSingleBasis pA a₁ y₁) *
            cockerhamSingleBasis pB a₂ y₂ := by
        refine Finset.sum_congr rfl fun y₂ _ => ?_
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun y₁ _ => by ring
      rw [hre]
      ring
    simp_rw [hsplit]
    rw [← Finset.mul_sum,
      cockerhamSingle_expand hpB0 hpB1
        (fun y₂ => ∑ y₁ : Fin 3, hwWeight pA y₁ * G (y₁, y₂) * cockerhamSingleBasis pA a₁ y₁) j]
    ring
  simp_rw [hstep1]
  exact cockerhamSingle_expand hpA0 hpA1 (fun y₁ => G (y₁, j)) i

/-- Source: cockerham1954; kempthorne1954. -/
theorem cockerhamCoeff_zero (pA pB : ℝ) (G : Fin 3 × Fin 3 → ℝ) :
    cockerhamCoeff pA pB G (0, 0) = cockerhamMean pA pB G := by
  unfold cockerhamCoeff cockerhamInner cockerhamBasis cockerhamNormSq
    cockerhamSingleBasis cockerhamSingleNormSq cockerhamMean
  simp

/-- Source: cockerham1954; kempthorne1954. -/
theorem cockerham_variance_decomposition {pA pB : ℝ} (hpA0 : 0 < pA) (hpA1 : pA < 1)
    (hpB0 : 0 < pB) (hpB1 : pB < 1) (G : Fin 3 × Fin 3 → ℝ) :
    cockerhamVar pA pB G =
      cockerhamVA pA pB G + cockerhamVD pA pB G + cockerhamVAA pA pB G +
        cockerhamVAD pA pB G + cockerhamVDD pA pB G := by
  have hexp : ∀ x : Fin 3 × Fin 3, G x - cockerhamMean pA pB G =
      ∑ a : Fin 3 × Fin 3,
        (if a = (0, 0) then 0 else cockerhamCoeff pA pB G a) * cockerhamBasis pA pB a x := by
    intro x
    have h1 := cockerham_expansion hpA0 hpA1 hpB0 hpB1 G x
    have h0 : cockerhamCoeff pA pB G (0, 0) * cockerhamBasis pA pB (0, 0) x =
        cockerhamMean pA pB G := by
      rw [cockerhamCoeff_zero]
      simp [cockerhamBasis, cockerhamSingleBasis]
    have hsplit : (∑ a : Fin 3 × Fin 3, cockerhamCoeff pA pB G a * cockerhamBasis pA pB a x) =
        cockerhamCoeff pA pB G (0, 0) * cockerhamBasis pA pB (0, 0) x +
        ∑ a : Fin 3 × Fin 3,
          (if a = (0, 0) then 0 else cockerhamCoeff pA pB G a) * cockerhamBasis pA pB a x := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ((0, 0) : Fin 3 × Fin 3))]
      congr 1
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ((0, 0) : Fin 3 × Fin 3))]
      simp only [ite_true, zero_mul, zero_add]
      refine Finset.sum_congr rfl fun a ha => ?_
      have hne : a ≠ (0, 0) := Finset.ne_of_mem_erase ha
      simp [hne]
    linarith
  let c' : Fin 3 × Fin 3 → ℝ := fun a => if a = (0, 0) then 0 else cockerhamCoeff pA pB G a
  have hvar : cockerhamVar pA pB G =
      ∑ a : Fin 3 × Fin 3, c' a ^ 2 * cockerhamNormSq pA pB a := by
    unfold cockerhamVar
    have hexp' : ∀ x : Fin 3 × Fin 3, G x - cockerhamMean pA pB G =
        ∑ a : Fin 3 × Fin 3, c' a * cockerhamBasis pA pB a x := hexp
    simp_rw [hexp']
    have hre : (∑ x : Fin 3 × Fin 3,
        hwProdWeight pA pB x * (∑ a : Fin 3 × Fin 3, c' a * cockerhamBasis pA pB a x) ^ 2) =
        ∑ a : Fin 3 × Fin 3, ∑ b : Fin 3 × Fin 3, c' a * c' b *
          cockerhamInner pA pB (cockerhamBasis pA pB a) (cockerhamBasis pA pB b) := by
      calc
        (∑ x, hwProdWeight pA pB x * (∑ a, c' a * cockerhamBasis pA pB a x) ^ 2)
          = ∑ x, ∑ a, ∑ b,
              hwProdWeight pA pB x * (c' a * cockerhamBasis pA pB a x) *
                (c' b * cockerhamBasis pA pB b x) := by
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [sq, Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun b _ => by ring
        _ = ∑ a, ∑ x, ∑ b,
              hwProdWeight pA pB x * (c' a * cockerhamBasis pA pB a x) *
                (c' b * cockerhamBasis pA pB b x) := Finset.sum_comm
        _ = ∑ a, ∑ b, ∑ x,
              hwProdWeight pA pB x * (c' a * cockerhamBasis pA pB a x) *
                (c' b * cockerhamBasis pA pB b x) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = _ := by
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
            unfold cockerhamInner
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun x _ => by ring
    rw [hre]
    simp_rw [cockerhamBasis_orthogonal]
    refine Finset.sum_congr rfl fun a _ => by simp [sq]
  rw [hvar, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_three, c', cockerhamVA, cockerhamVD, cockerhamVAA,
    cockerhamVAD, cockerhamVDD, cockerhamCompVar]
  norm_num
  ring

/-- Source: cockerham1954; kempthorne1954. -/
def singleLocusIBD1Kernel (p : ℝ) : Fin 3 → Fin 3 → ℝ
  | 0, 0 => (1 - p) ^ 3
  | 0, 1 => p * (1 - p) ^ 2
  | 0, 2 => 0
  | 1, 0 => p * (1 - p) ^ 2
  | 1, 1 => p * (1 - p)
  | 1, 2 => p ^ 2 * (1 - p)
  | 2, 0 => 0
  | 2, 1 => p ^ 2 * (1 - p)
  | 2, 2 => p ^ 3

/-- Source: cockerham1954; kempthorne1954. -/
def singleLocusRelKernel (p φ Δ₇ : ℝ) (i j : Fin 3) : ℝ :=
  (1 - 4 * φ + Δ₇) * (hwWeight p i * hwWeight p j) +
    (4 * φ - 2 * Δ₇) * singleLocusIBD1Kernel p i j +
    Δ₇ * (if i = j then hwWeight p i else 0)

/-- Source: cockerham1954; kempthorne1954. -/
def twoLocusRelKernel (pA pB φ Δ₇ : ℝ) (x y : Fin 3 × Fin 3) : ℝ :=
  singleLocusRelKernel pA φ Δ₇ x.1 y.1 * singleLocusRelKernel pB φ Δ₇ x.2 y.2

/-- Source: cockerham1954; kempthorne1954. -/
def relativeCovariance (pA pB φ Δ₇ : ℝ) (G : Fin 3 × Fin 3 → ℝ) : ℝ :=
  ∑ x : Fin 3 × Fin 3, ∑ y : Fin 3 × Fin 3,
    twoLocusRelKernel pA pB φ Δ₇ x y *
      (G x - cockerhamMean pA pB G) * (G y - cockerhamMean pA pB G)

private def singleRelEig (φ Δ₇ : ℝ) : Fin 3 → ℝ
  | 0 => 1
  | 1 => 2 * φ
  | 2 => Δ₇

private theorem singleLocusRelKernel_basis_inner (p φ Δ₇ : ℝ) (a b : Fin 3) :
    (∑ i : Fin 3, ∑ j : Fin 3,
      singleLocusRelKernel p φ Δ₇ i j *
        cockerhamSingleBasis p a i * cockerhamSingleBasis p b j) =
      if a = b then singleRelEig φ Δ₇ a * cockerhamSingleNormSq p a else 0 := by
  fin_cases a <;> fin_cases b <;>
    simp [Fin.sum_univ_three, singleLocusRelKernel, singleLocusIBD1Kernel, hwWeight,
      cockerhamSingleBasis, cockerhamSingleNormSq, singleRelEig] <;> ring

/-- Source: cockerham1954; kempthorne1954. -/
theorem cockerham_relative_covariance {pA pB : ℝ} (hpA0 : 0 < pA) (hpA1 : pA < 1)
    (hpB0 : 0 < pB) (hpB1 : pB < 1) (φ Δ₇ : ℝ) (G : Fin 3 × Fin 3 → ℝ) :
    relativeCovariance pA pB φ Δ₇ G =
      2 * φ * cockerhamVA pA pB G +
        Δ₇ * cockerhamVD pA pB G +
        (2 * φ) ^ 2 * cockerhamVAA pA pB G +
        2 * φ * Δ₇ * cockerhamVAD pA pB G +
        Δ₇ ^ 2 * cockerhamVDD pA pB G := by
  let c' : Fin 3 × Fin 3 → ℝ := fun a => if a = (0, 0) then 0 else cockerhamCoeff pA pB G a
  have hexp : ∀ x : Fin 3 × Fin 3, G x - cockerhamMean pA pB G =
      ∑ a : Fin 3 × Fin 3, c' a * cockerhamBasis pA pB a x := by
    intro x
    have h1 := cockerham_expansion hpA0 hpA1 hpB0 hpB1 G x
    have h0 : cockerhamCoeff pA pB G (0, 0) * cockerhamBasis pA pB (0, 0) x =
        cockerhamMean pA pB G := by
      rw [cockerhamCoeff_zero]
      simp [cockerhamBasis, cockerhamSingleBasis]
    have hsplit : (∑ a : Fin 3 × Fin 3, cockerhamCoeff pA pB G a * cockerhamBasis pA pB a x) =
        cockerhamCoeff pA pB G (0, 0) * cockerhamBasis pA pB (0, 0) x +
        ∑ a : Fin 3 × Fin 3, c' a * cockerhamBasis pA pB a x := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ((0, 0) : Fin 3 × Fin 3))]
      congr 1
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ((0, 0) : Fin 3 × Fin 3))]
      simp only [c', ite_true, zero_mul, zero_add]
      refine Finset.sum_congr rfl fun a ha => ?_
      have hne : a ≠ (0, 0) := Finset.ne_of_mem_erase ha
      simp [hne]
    linarith
  have hker : ∀ a b : Fin 3 × Fin 3,
      (∑ x : Fin 3 × Fin 3, ∑ y : Fin 3 × Fin 3,
        twoLocusRelKernel pA pB φ Δ₇ x y *
          cockerhamBasis pA pB a x * cockerhamBasis pA pB b y) =
      if a = b then singleRelEig φ Δ₇ a.1 * singleRelEig φ Δ₇ a.2 * cockerhamNormSq pA pB a
        else 0 := fun a b => by
    unfold twoLocusRelKernel cockerhamBasis cockerhamNormSq
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    have hfact :
        (∑ i₁ : Fin 3, ∑ i₂ : Fin 3, ∑ j₁ : Fin 3, ∑ j₂ : Fin 3,
          singleLocusRelKernel pA φ Δ₇ i₁ j₁ * singleLocusRelKernel pB φ Δ₇ i₂ j₂ *
            (cockerhamSingleBasis pA a.1 i₁ * cockerhamSingleBasis pB a.2 i₂) *
            (cockerhamSingleBasis pA b.1 j₁ * cockerhamSingleBasis pB b.2 j₂)) =
        (∑ i₁ : Fin 3, ∑ j₁ : Fin 3,
          singleLocusRelKernel pA φ Δ₇ i₁ j₁ *
            cockerhamSingleBasis pA a.1 i₁ * cockerhamSingleBasis pA b.1 j₁) *
        (∑ i₂ : Fin 3, ∑ j₂ : Fin 3,
          singleLocusRelKernel pB φ Δ₇ i₂ j₂ *
            cockerhamSingleBasis pB a.2 i₂ * cockerhamSingleBasis pB b.2 j₂) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i₁ _ => ?_
      rw [Finset.sum_comm]
      have h1 : (∑ j₁ : Fin 3, ∑ i₂ : Fin 3, ∑ j₂ : Fin 3,
          singleLocusRelKernel pA φ Δ₇ i₁ j₁ * singleLocusRelKernel pB φ Δ₇ i₂ j₂ *
            (cockerhamSingleBasis pA a.1 i₁ * cockerhamSingleBasis pB a.2 i₂) *
            (cockerhamSingleBasis pA b.1 j₁ * cockerhamSingleBasis pB b.2 j₂)) =
          (∑ j₁ : Fin 3,
            singleLocusRelKernel pA φ Δ₇ i₁ j₁ *
              cockerhamSingleBasis pA a.1 i₁ * cockerhamSingleBasis pA b.1 j₁) *
          (∑ i₂ : Fin 3, ∑ j₂ : Fin 3,
            singleLocusRelKernel pB φ Δ₇ i₂ j₂ *
              cockerhamSingleBasis pB a.2 i₂ * cockerhamSingleBasis pB b.2 j₂) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j₁ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i₂ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j₂ _ => by ring
      exact h1
    rw [hfact, singleLocusRelKernel_basis_inner, singleLocusRelKernel_basis_inner]
    rcases a with ⟨a₁, a₂⟩
    rcases b with ⟨b₁, b₂⟩
    by_cases h1 : a₁ = b₁ <;> by_cases h2 : a₂ = b₂ <;> simp [h1, h2]
    ring
  have hcov : relativeCovariance pA pB φ Δ₇ G =
      ∑ a : Fin 3 × Fin 3,
        c' a ^ 2 * (singleRelEig φ Δ₇ a.1 * singleRelEig φ Δ₇ a.2 * cockerhamNormSq pA pB a) := by
    unfold relativeCovariance
    simp_rw [hexp]
    have hre : (∑ x : Fin 3 × Fin 3, ∑ y : Fin 3 × Fin 3,
        twoLocusRelKernel pA pB φ Δ₇ x y *
          (∑ a : Fin 3 × Fin 3, c' a * cockerhamBasis pA pB a x) *
          (∑ b : Fin 3 × Fin 3, c' b * cockerhamBasis pA pB b y)) =
        ∑ a : Fin 3 × Fin 3, ∑ b : Fin 3 × Fin 3, c' a * c' b *
          (∑ x : Fin 3 × Fin 3, ∑ y : Fin 3 × Fin 3,
            twoLocusRelKernel pA pB φ Δ₇ x y *
              cockerhamBasis pA pB a x * cockerhamBasis pA pB b y) := by
      calc
        (∑ x, ∑ y, twoLocusRelKernel pA pB φ Δ₇ x y *
            (∑ a, c' a * cockerhamBasis pA pB a x) *
            (∑ b, c' b * cockerhamBasis pA pB b y))
          = ∑ x, ∑ y, ∑ a, ∑ b,
              twoLocusRelKernel pA pB φ Δ₇ x y *
                (c' a * cockerhamBasis pA pB a x) *
                (c' b * cockerhamBasis pA pB b y) := by
            refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
            calc
              twoLocusRelKernel pA pB φ Δ₇ x y *
                  (∑ a, c' a * cockerhamBasis pA pB a x) *
                  (∑ b, c' b * cockerhamBasis pA pB b y)
                = (∑ a, twoLocusRelKernel pA pB φ Δ₇ x y *
                    (c' a * cockerhamBasis pA pB a x)) *
                  (∑ b, c' b * cockerhamBasis pA pB b y) := by
                  congr 1
                  exact Finset.mul_sum _ _ _
              _ = ∑ a, (twoLocusRelKernel pA pB φ Δ₇ x y *
                    (c' a * cockerhamBasis pA pB a x)) *
                  (∑ b, c' b * cockerhamBasis pA pB b y) := Finset.sum_mul _ _ _
              _ = ∑ a, ∑ b, twoLocusRelKernel pA pB φ Δ₇ x y *
                    (c' a * cockerhamBasis pA pB a x) *
                    (c' b * cockerhamBasis pA pB b y) :=
                  Finset.sum_congr rfl fun a _ => Finset.mul_sum _ _ _
        _ = ∑ a, ∑ b, ∑ x, ∑ y,
              twoLocusRelKernel pA pB φ Δ₇ x y *
                (c' a * cockerhamBasis pA pB a x) *
                (c' b * cockerhamBasis pA pB b y) := by
            calc
              (∑ x, ∑ y, ∑ a, ∑ b,
                  twoLocusRelKernel pA pB φ Δ₇ x y *
                    (c' a * cockerhamBasis pA pB a x) *
                    (c' b * cockerhamBasis pA pB b y))
                = ∑ x, ∑ a, ∑ y, ∑ b,
                    twoLocusRelKernel pA pB φ Δ₇ x y *
                      (c' a * cockerhamBasis pA pB a x) *
                      (c' b * cockerhamBasis pA pB b y) :=
                  Finset.sum_congr rfl fun _ _ => Finset.sum_comm
              _ = ∑ a, ∑ x, ∑ y, ∑ b,
                    twoLocusRelKernel pA pB φ Δ₇ x y *
                      (c' a * cockerhamBasis pA pB a x) *
                      (c' b * cockerhamBasis pA pB b y) := Finset.sum_comm
              _ = ∑ a, ∑ x, ∑ b, ∑ y,
                    twoLocusRelKernel pA pB φ Δ₇ x y *
                      (c' a * cockerhamBasis pA pB a x) *
                      (c' b * cockerhamBasis pA pB b y) :=
                  Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
              _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = _ := by
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun y _ => by ring
    rw [hre]
    simp_rw [hker]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp [sq]
  rw [hcov, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_three, c', singleRelEig, cockerhamVA, cockerhamVD, cockerhamVAA,
    cockerhamVAD, cockerhamVDD, cockerhamCompVar]
  norm_num
  ring

end CockerhamOrthogonalDecomposition

section TaylorViscousKinSelection

/-- Source: taylor1992_viscous, eq. (1)–(3). -/
noncomputable def taylorWholeRelatedness (N d : ℝ) : ℝ :=
  1 / (N - (N - 1) * (1 - d) ^ 2)

/-- Source: taylor1992_viscous, eq. (1)–(3). -/
noncomputable def taylorOtherRelatedness (N d : ℝ) : ℝ :=
  (1 - d) ^ 2 / (N - (N - 1) * (1 - d) ^ 2)

/-- Source: taylor1992_viscous, eq. (3). -/
noncomputable def taylorOtherIF (N d b c : ℝ) : ℝ :=
  -c + b * taylorOtherRelatedness N d -
    (1 - d) ^ 2 * (b - c) * taylorWholeRelatedness N d

/-- Source: taylor1992_viscous, eq. (3). -/
noncomputable def taylorWholeIF (N d b c : ℝ) : ℝ :=
  -c + b * taylorWholeRelatedness N d -
    (1 - d) ^ 2 * (b - c) * taylorWholeRelatedness N d

private theorem taylorDen_pos {N d : ℝ} (hN : 1 ≤ N) (hd0 : 0 < d) (hd1 : d ≤ 1) :
    0 < N - (N - 1) * (1 - d) ^ 2 := by
  have h1 : (1 - d) ^ 2 < 1 := by
    have : 0 ≤ 1 - d := sub_nonneg.mpr hd1
    have : 1 - d < 1 := by linarith
    nlinarith
  nlinarith

/-- Source: taylor1992_viscous, eq. (1)–(2). -/
theorem taylorWholeRelatedness_eq {N d : ℝ} (hN : 1 ≤ N) (hd0 : 0 < d) (hd1 : d ≤ 1) :
    taylorWholeRelatedness N d =
      1 / N + (1 - 1 / N) * (1 - d) ^ 2 * taylorWholeRelatedness N d := by
  unfold taylorWholeRelatedness
  have hN0 : N ≠ 0 := by linarith
  have hden : N - (N - 1) * (1 - d) ^ 2 ≠ 0 := ne_of_gt (taylorDen_pos hN hd0 hd1)
  field_simp [hN0, hden]
  ring

/-- Source: taylor1992_viscous, eq. (1)–(2). -/
theorem taylorOtherRelatedness_eq_scale_whole (N d : ℝ) :
    taylorOtherRelatedness N d = (1 - d) ^ 2 * taylorWholeRelatedness N d := by
  unfold taylorOtherRelatedness taylorWholeRelatedness
  ring

/-- Source: taylor1992_viscous, eq. (1)–(2). -/
theorem taylorOtherRelatedness_lt_one {N d : ℝ} (hN : 1 ≤ N) (hd0 : 0 < d) (hd1 : d ≤ 1) :
    taylorOtherRelatedness N d < 1 := by
  unfold taylorOtherRelatedness
  have hden := taylorDen_pos hN hd0 hd1
  rw [div_lt_one hden]
  have h1 : (1 - d) ^ 2 < 1 := by
    have : 0 ≤ 1 - d := sub_nonneg.mpr hd1
    have : 1 - d < 1 := by linarith
    nlinarith
  nlinarith

/-- Source: taylor1992_viscous, eq. (3). -/
theorem taylor_other_only_cancellation (N d b c : ℝ) :
    taylorOtherIF N d b c = -c * (1 - taylorOtherRelatedness N d) := by
  unfold taylorOtherIF
  rw [taylorOtherRelatedness_eq_scale_whole]
  ring

/-- Source: taylor1992_viscous, eq. (3). -/
theorem taylor_other_only_neg {N d b c : ℝ} (hN : 1 ≤ N) (hd0 : 0 < d) (hd1 : d ≤ 1)
    (hc : 0 < c) :
    taylorOtherIF N d b c < 0 := by
  rw [taylor_other_only_cancellation]
  have hlt := taylorOtherRelatedness_lt_one hN hd0 hd1
  nlinarith

/-- Source: taylor1992_viscous, eq. (3). -/
theorem taylor_whole_patch_cancellation {N d b c : ℝ} (hN : 1 ≤ N) (hd0 : 0 < d) (hd1 : d ≤ 1) :
    taylorWholeIF N d b c = (1 - taylorOtherRelatedness N d) * (b / N - c) := by
  unfold taylorWholeIF taylorWholeRelatedness taylorOtherRelatedness
  have hN0 : N ≠ 0 := by linarith
  have hden : N - (N - 1) * (1 - d) ^ 2 ≠ 0 := ne_of_gt (taylorDen_pos hN hd0 hd1)
  field_simp [hN0, hden]
  ring

/-- Source: taylor1992_viscous, eq. (3). -/
theorem taylor_whole_patch_pos_iff {N d b c : ℝ} (hN : 1 ≤ N) (hd0 : 0 < d) (hd1 : d ≤ 1)
    (hc : 0 < c) :
    0 < taylorWholeIF N d b c ↔ N < b / c := by
  rw [taylor_whole_patch_cancellation hN hd0 hd1]
  have h1R : 0 < 1 - taylorOtherRelatedness N d :=
    sub_pos.mpr (taylorOtherRelatedness_lt_one hN hd0 hd1)
  have hNpos : 0 < N := by linarith
  rw [mul_pos_iff_of_pos_left h1R, sub_pos, lt_div_iff₀ hNpos, lt_div_iff₀ hc]
  constructor <;> intro h <;> linarith

/-- Source: taylor1992_viscous, eq. (1)–(2). -/
noncomputable def taylorIBDStep (N d R : ℝ) : ℝ :=
  1 / N + (1 - 1 / N) * (1 - d) ^ 2 * R

/-- Source: taylor1992_viscous, eq. (1)–(2). -/
theorem taylorIBDStep_contraction {N d R : ℝ} (hN : 1 ≤ N) (hd0 : 0 < d) (hd1 : d ≤ 1) :
    |taylorIBDStep N d R - taylorWholeRelatedness N d| =
      (1 - 1 / N) * (1 - d) ^ 2 * |R - taylorWholeRelatedness N d| := by
  have hfix := taylorWholeRelatedness_eq hN hd0 hd1
  have hdiff : taylorIBDStep N d R - taylorWholeRelatedness N d =
      (1 - 1 / N) * (1 - d) ^ 2 * (R - taylorWholeRelatedness N d) := by
    conv_lhs => rw [hfix]
    unfold taylorIBDStep
    ring
  have hNpos : 0 < N := by linarith
  have h1N : 0 ≤ 1 - 1 / N := by
    rw [sub_nonneg, div_le_one hNpos]
    exact hN
  have hcoef : 0 ≤ (1 - 1 / N) * (1 - d) ^ 2 := mul_nonneg h1N (sq_nonneg _)
  rw [hdiff, abs_mul, abs_of_nonneg hcoef]

/-- Source: taylor1992_viscous, eq. (1)–(2). -/
theorem taylorIBDStep_tendsto_wholeRelatedness {N d R₀ : ℝ}
    (hN : 1 ≤ N) (hd0 : 0 < d) (hd1 : d ≤ 1) :
    Tendsto (fun n : ℕ => (taylorIBDStep N d)^[n] R₀) atTop
      (𝓝 (taylorWholeRelatedness N d)) := by
  set Rstar := taylorWholeRelatedness N d
  set q : ℝ := (1 - 1 / N) * (1 - d) ^ 2
  have hNpos : 0 < N := by linarith
  have h1N0 : 0 ≤ 1 - 1 / N := by rw [sub_nonneg, div_le_one hNpos]; exact hN
  have h1N1 : 1 - 1 / N < 1 := by linarith [div_pos one_pos hNpos]
  have hd2_0 : 0 ≤ (1 - d) ^ 2 := sq_nonneg _
  have hd2_1 : (1 - d) ^ 2 < 1 := by
    have : 0 ≤ 1 - d := sub_nonneg.mpr hd1
    have : 1 - d < 1 := by linarith
    nlinarith
  have hq0 : 0 ≤ q := mul_nonneg h1N0 hd2_0
  have hq1 : q < 1 := by nlinarith
  have hbound : ∀ n : ℕ, |(taylorIBDStep N d)^[n] R₀ - Rstar| = q ^ n * |R₀ - Rstar| := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', taylorIBDStep_contraction hN hd0 hd1, ih, pow_succ']
      ring
  rw [Metric.tendsto_atTop]
  have hpow : Tendsto (fun n : ℕ => q ^ n * |R₀ - Rstar|) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).mul_const |R₀ - Rstar|
  intro ε hε
  obtain ⟨M, hM⟩ := (Metric.tendsto_atTop.mp hpow) ε hε
  refine ⟨M, fun n hn => ?_⟩
  rw [Real.dist_eq, hbound n]
  have h1 := hM n hn
  rwa [Real.dist_eq, sub_zero,
    abs_of_nonneg (mul_nonneg (pow_nonneg hq0 n) (abs_nonneg _))] at h1

/-- Source: taylor1992_viscous, eq. (1)–(3). -/
noncomputable def viscousFitness (d fFocal fPatch : ℝ) : ℝ :=
  (1 - d) * (fFocal / ((1 - d) * fPatch + d)) + d * fFocal

/-- Source: taylor1992_viscous, eq. (1)–(3). -/
theorem viscousFitness_hasDerivAt_local (d : ℝ) {fFocal fPatch : ℝ → ℝ}
    {dfFocal dfPatch : ℝ} (hfF0 : fFocal 0 = 1) (hfP0 : fPatch 0 = 1)
    (hfF : HasDerivAt fFocal dfFocal 0) (hfP : HasDerivAt fPatch dfPatch 0) :
    HasDerivAt (fun x => viscousFitness d (fFocal x) (fPatch x))
      (dfFocal - (1 - d) ^ 2 * dfPatch) 0 := by
  have hg : HasDerivAt (fun x => (1 - d) * fPatch x + d) ((1 - d) * dfPatch) 0 := by
    simpa using (hfP.const_mul (1 - d)).add_const d
  have hg0 : (1 - d) * fPatch 0 + d = 1 := by rw [hfP0]; ring
  have hdiv : HasDerivAt (fun x => fFocal x / ((1 - d) * fPatch x + d))
      ((dfFocal * ((1 - d) * fPatch 0 + d) - fFocal 0 * ((1 - d) * dfPatch)) /
        ((1 - d) * fPatch 0 + d) ^ 2) 0 :=
    hfF.div hg (by rw [hg0]; exact one_ne_zero)
  have hfull := (hdiv.const_mul (1 - d)).add (hfF.const_mul d)
  convert hfull using 1
  · funext x; rfl
  · rw [hfF0, hg0]; ring

/-- Source: taylor1992_viscous, eq. (3). -/
noncomputable def viscousOtherFitness (N d b c x y : ℝ) : ℝ :=
  viscousFitness d (1 - c * x + b * y) (1 + (b - c) * (x + (N - 1) * y) / N)

/-- Source: taylor1992_viscous, eq. (3). -/
noncomputable def viscousWholeFitness (N d b c x y : ℝ) : ℝ :=
  viscousFitness d (1 - c * x + b * (x + (N - 1) * y) / N)
    (1 + (b - c) * (x + (N - 1) * y) / N)

/-- Source: taylor1992_viscous, eq. (3). -/
noncomputable def viscousPerCapitaFitness (N d b c x y : ℝ) : ℝ :=
  viscousFitness d (1 - c * x + b * (x + (N - 1) * y))
    (1 + (N * b - c) * (x + (N - 1) * y) / N)

private theorem hasDerivAt_linear_one (a : ℝ) :
    HasDerivAt (fun x : ℝ => 1 + a * x) a 0 := by
  simpa using ((hasDerivAt_id (0 : ℝ)).const_mul a).const_add (1 : ℝ)

private theorem taylorRelatedness_avg_eq_whole {N d : ℝ}
    (hN : 1 ≤ N) (hd0 : 0 < d) (hd1 : d ≤ 1) :
    1 / N + ((N - 1) / N) * taylorOtherRelatedness N d = taylorWholeRelatedness N d := by
  unfold taylorOtherRelatedness taylorWholeRelatedness
  have hN0 : N ≠ 0 := by linarith
  have hden : N - (N - 1) * (1 - d) ^ 2 ≠ 0 := ne_of_gt (taylorDen_pos hN hd0 hd1)
  field_simp [hN0, hden]
  ring

/-- Source: taylor1992_viscous, eq. (3). -/
theorem viscous_other_only_IF_eq {N d b c : ℝ} (hN : 1 ≤ N) (hd0 : 0 < d) (hd1 : d ≤ 1) :
    deriv (fun x => viscousOtherFitness N d b c x 0) 0 +
      deriv (fun y => viscousOtherFitness N d b c 0 y) 0 * taylorOtherRelatedness N d =
    taylorOtherIF N d b c := by
  have hdx : HasDerivAt (fun x => viscousOtherFitness N d b c x 0)
      ((-c) - (1 - d) ^ 2 * ((b - c) / N)) 0 := by
    apply viscousFitness_hasDerivAt_local d (by ring) (by ring)
    · convert hasDerivAt_linear_one (-c) using 1; funext x; ring
    · convert hasDerivAt_linear_one ((b - c) / N) using 1; funext x; ring
  have hdy : HasDerivAt (fun y => viscousOtherFitness N d b c 0 y)
      (b - (1 - d) ^ 2 * ((b - c) * (N - 1) / N)) 0 := by
    apply viscousFitness_hasDerivAt_local d (by ring) (by ring)
    · convert hasDerivAt_linear_one b using 1; funext y; ring
    · convert hasDerivAt_linear_one ((b - c) * (N - 1) / N) using 1; funext y; ring
  rw [hdx.deriv, hdy.deriv]
  have havg := taylorRelatedness_avg_eq_whole hN hd0 hd1
  unfold taylorOtherIF
  calc
    -c - (1 - d) ^ 2 * ((b - c) / N) +
        (b - (1 - d) ^ 2 * ((b - c) * (N - 1) / N)) * taylorOtherRelatedness N d
      = -c + b * taylorOtherRelatedness N d -
          (1 - d) ^ 2 * (b - c) * (1 / N + ((N - 1) / N) * taylorOtherRelatedness N d) := by
        ring
    _ = -c + b * taylorOtherRelatedness N d -
          (1 - d) ^ 2 * (b - c) * taylorWholeRelatedness N d := by rw [havg]

/-- Source: taylor1992_viscous, eq. (3). -/
theorem viscous_whole_patch_IF_eq {N d b c : ℝ} (hN : 1 ≤ N) (hd0 : 0 < d) (hd1 : d ≤ 1) :
    deriv (fun x => viscousWholeFitness N d b c x 0) 0 +
      deriv (fun y => viscousWholeFitness N d b c 0 y) 0 * taylorOtherRelatedness N d =
    taylorWholeIF N d b c := by
  have hdx : HasDerivAt (fun x => viscousWholeFitness N d b c x 0)
      ((-c + b / N) - (1 - d) ^ 2 * ((b - c) / N)) 0 := by
    apply viscousFitness_hasDerivAt_local d (by ring) (by ring)
    · convert hasDerivAt_linear_one (-c + b / N) using 1; funext x; ring
    · convert hasDerivAt_linear_one ((b - c) / N) using 1; funext x; ring
  have hdy : HasDerivAt (fun y => viscousWholeFitness N d b c 0 y)
      ((b * (N - 1) / N) - (1 - d) ^ 2 * ((b - c) * (N - 1) / N)) 0 := by
    apply viscousFitness_hasDerivAt_local d (by ring) (by ring)
    · convert hasDerivAt_linear_one (b * (N - 1) / N) using 1; funext y; ring
    · convert hasDerivAt_linear_one ((b - c) * (N - 1) / N) using 1; funext y; ring
  rw [hdx.deriv, hdy.deriv]
  have havg := taylorRelatedness_avg_eq_whole hN hd0 hd1
  unfold taylorWholeIF
  calc
    -c + b / N - (1 - d) ^ 2 * ((b - c) / N) +
        (b * (N - 1) / N - (1 - d) ^ 2 * ((b - c) * (N - 1) / N)) *
          taylorOtherRelatedness N d
      = -c + b * (1 / N + ((N - 1) / N) * taylorOtherRelatedness N d) -
          (1 - d) ^ 2 * (b - c) * (1 / N + ((N - 1) / N) * taylorOtherRelatedness N d) := by
        ring
    _ = -c + b * taylorWholeRelatedness N d -
          (1 - d) ^ 2 * (b - c) * taylorWholeRelatedness N d := by rw [havg]

/-- Source: taylor1992_viscous, eq. (3). -/
theorem viscous_perCapita_IF_eq {N d b c : ℝ} (hN : 1 ≤ N) (hd0 : 0 < d) (hd1 : d ≤ 1) :
    deriv (fun x => viscousPerCapitaFitness N d b c x 0) 0 +
      deriv (fun y => viscousPerCapitaFitness N d b c 0 y) 0 * taylorOtherRelatedness N d =
    (1 - taylorOtherRelatedness N d) * (b - c) := by
  have hdx : HasDerivAt (fun x => viscousPerCapitaFitness N d b c x 0)
      ((b - c) - (1 - d) ^ 2 * ((N * b - c) / N)) 0 := by
    apply viscousFitness_hasDerivAt_local d (by ring) (by ring)
    · convert hasDerivAt_linear_one (b - c) using 1; funext x; ring
    · convert hasDerivAt_linear_one ((N * b - c) / N) using 1; funext x; ring
  have hdy : HasDerivAt (fun y => viscousPerCapitaFitness N d b c 0 y)
      ((b * (N - 1)) - (1 - d) ^ 2 * ((N * b - c) * (N - 1) / N)) 0 := by
    apply viscousFitness_hasDerivAt_local d (by ring) (by ring)
    · convert hasDerivAt_linear_one (b * (N - 1)) using 1; funext y; ring
    · convert hasDerivAt_linear_one ((N * b - c) * (N - 1) / N) using 1; funext y; ring
  rw [hdx.deriv, hdy.deriv]
  have hN0 : N ≠ 0 := by linarith
  have havg := taylorRelatedness_avg_eq_whole hN hd0 hd1
  have hcancel := taylor_whole_patch_cancellation hN hd0 hd1 (b := N * b) (c := c)
  unfold taylorWholeIF at hcancel
  calc
    b - c - (1 - d) ^ 2 * ((N * b - c) / N) +
        (b * (N - 1) - (1 - d) ^ 2 * ((N * b - c) * (N - 1) / N)) *
          taylorOtherRelatedness N d
      = -c + (N * b) * (1 / N + ((N - 1) / N) * taylorOtherRelatedness N d) -
          (1 - d) ^ 2 * (N * b - c) *
            (1 / N + ((N - 1) / N) * taylorOtherRelatedness N d) := by
        field_simp [hN0]; ring
    _ = -c + (N * b) * taylorWholeRelatedness N d -
          (1 - d) ^ 2 * (N * b - c) * taylorWholeRelatedness N d := by rw [havg]
    _ = (1 - taylorOtherRelatedness N d) * (N * b / N - c) := hcancel
    _ = (1 - taylorOtherRelatedness N d) * (b - c) := by
        rw [mul_div_cancel_left₀ b hN0]

/-- Source: taylor1992_viscous, eq. (3). -/
theorem viscous_perCapita_IF_pos_iff {N d b c : ℝ}
    (hN : 1 ≤ N) (hd0 : 0 < d) (hd1 : d ≤ 1) :
    0 < deriv (fun x => viscousPerCapitaFitness N d b c x 0) 0 +
      deriv (fun y => viscousPerCapitaFitness N d b c 0 y) 0 * taylorOtherRelatedness N d ↔
    0 < b - c := by
  rw [viscous_perCapita_IF_eq hN hd0 hd1]
  have h1R : 0 < 1 - taylorOtherRelatedness N d :=
    sub_pos.mpr (taylorOtherRelatedness_lt_one hN hd0 hd1)
  exact mul_pos_iff_of_pos_left h1R

end TaylorViscousKinSelection

end Rhone.Dynamics.DriftLoadAndGeneticsSystems
