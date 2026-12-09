/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Mathlib.Probability.Process.Stopping
public import Mathlib.Topology.Instances.NNReal.Lemmas
public import Mathlib.Topology.Order.Cadlag
public import Mathlib.Algebra.Order.Floor.Semifield
public import Mathlib.Analysis.SpecificLimits.Basic

/-! # Dyadic approximation of bounded stopping times from above -/

@[expose] public section

namespace Rhone.MarkovChain

open MeasureTheory Filter Topology Finset
open scoped NNReal

/-- Source: ethier_kurtz1986, ch. 4, sec. 2. -/
noncomputable def dyadicCeilTime (n : ℕ) (t : ℝ≥0) : ℝ≥0 :=
  (⌈(t : ℝ) * (2 : ℝ) ^ n⌉₊ : ℝ≥0) / (2 : ℝ≥0) ^ n

private theorem coe_dyadicCeilTime (n : ℕ) (t : ℝ≥0) :
    (dyadicCeilTime n t : ℝ) = (⌈(t : ℝ) * (2 : ℝ) ^ n⌉₊ : ℝ) / (2 : ℝ) ^ n := by
  simp [dyadicCeilTime]

/-- Source: ethier_kurtz1986, ch. 4, sec. 2. -/
theorem le_dyadicCeilTime (n : ℕ) (t : ℝ≥0) : t ≤ dyadicCeilTime n t := by
  apply NNReal.coe_le_coe.mp
  rw [coe_dyadicCeilTime, le_div_iff₀ (by positivity)]
  exact Nat.le_ceil _

/-- Source: ethier_kurtz1986, ch. 4, sec. 2. -/
theorem tendsto_dyadicCeilTime (t : ℝ≥0) : Tendsto (fun n => dyadicCeilTime n t) atTop (𝓝 t) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  have hgeom : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) hgeom
  change |(dyadicCeilTime n t : ℝ) - (t : ℝ)| ≤ (1 / 2 : ℝ) ^ n
  rw [abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr (le_dyadicCeilTime n t))),
    coe_dyadicCeilTime, one_div_pow]
  have hc := (Nat.ceil_lt_add_one (show 0 ≤ (t : ℝ) * (2 : ℝ) ^ n by positivity)).le
  have hd := (div_le_div_iff_of_pos_right (show 0 < (2 : ℝ) ^ n by positivity)).mpr hc
  have he : ((t : ℝ) * (2 : ℝ) ^ n + 1) / (2 : ℝ) ^ n =
      (t : ℝ) + 1 / (2 : ℝ) ^ n := by
    rw [add_div, mul_div_cancel_right₀ _ (by positivity)]
  rw [he] at hd
  linarith

/-- Source: ethier_kurtz1986, ch. 4, sec. 2. -/
theorem isStoppingTime_dyadicCeilTime {Ω : Type*} [MeasurableSpace Ω]
    {F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω)}
    {τ : Ω → ℝ≥0} (hτ : IsStoppingTime F (fun p => (τ p : WithTop ℝ≥0))) (n : ℕ) :
    IsStoppingTime F (fun p => (dyadicCeilTime n (τ p) : WithTop ℝ≥0)) := by
  intro t
  let u : ℝ≥0 := (⌊(t : ℝ) * (2 : ℝ) ^ n⌋₊ : ℝ≥0) / (2 : ℝ≥0) ^ n
  have hu : (u : ℝ) = (⌊(t : ℝ) * (2 : ℝ) ^ n⌋₊ : ℝ) / (2 : ℝ) ^ n := by simp [u]
  have hut : u ≤ t := NNReal.coe_le_coe.mp (by
    rw [hu, div_le_iff₀ (by positivity)]
    exact Nat.floor_le (by positivity))
  have he : {p | (dyadicCeilTime n (τ p) : WithTop ℝ≥0) ≤ t} =
      {p | (τ p : WithTop ℝ≥0) ≤ u} := by
    ext p
    simp only [Set.mem_ofPred_eq, WithTop.coe_le_coe, ← NNReal.coe_le_coe]
    rw [coe_dyadicCeilTime, hu, div_le_iff₀ (by positivity), le_div_iff₀ (by positivity),
      ← Nat.le_floor_iff (by positivity), Nat.ceil_le]
  rw [he]
  exact F.mono hut _ (hτ u)

/-- Source: ethier_kurtz1986, ch. 4, sec. 2. -/
theorem exists_finset_dyadicCeilTime_of_le {Ω : Type*} {τ : Ω → ℝ≥0}
    {b : ℝ≥0} (hb : ∀ p, τ p ≤ b) (n : ℕ) :
    ∃ V : Finset ℝ≥0, ∀ p, dyadicCeilTime n (τ p) ∈ V := by
  classical
  let k := ⌈(b : ℝ) * (2 : ℝ) ^ n⌉₊
  let f (j : ℕ) : ℝ≥0 := (j : ℝ≥0) / (2 : ℝ≥0) ^ n
  refine ⟨(Finset.Iic k).image f, fun p => Finset.mem_image.mpr ?_⟩
  refine ⟨⌈(τ p : ℝ) * (2 : ℝ) ^ n⌉₊, Finset.mem_Iic.mpr ?_, rfl⟩
  exact Nat.ceil_mono (mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr (hb p)) (by positivity))

/-- Source: ethier_kurtz1986, ch. 4, sec. 2. -/
theorem tendsto_comp_of_rightContinuous_of_eventually_ge {A B : Type*}
    [TopologicalSpace B] {l : Filter A} {u : A → ℝ≥0} {t : ℝ≥0} {f : ℝ≥0 → B}
    (hf : IsRightContinuous f) (hu : Tendsto u l (𝓝 t)) (hge : ∀ᶠ n in l, t ≤ u n) :
    Tendsto (fun n => f (u n)) l (𝓝 (f t)) :=
  (continuousWithinAt_Ioi_iff_Ici.mp (hf t)).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨hu, hge⟩)

end Rhone.MarkovChain
