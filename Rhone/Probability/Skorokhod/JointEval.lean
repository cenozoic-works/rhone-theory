/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Probability.Skorokhod.DyadicStoppingTime
public import Rhone.Probability.Skorokhod.Evaluation
public import Mathlib.MeasureTheory.Function.Floor

/-! # Joint measurability of compact path evaluation -/

@[expose] public section

namespace Rhone.MarkovChain

open MeasureTheory Filter Topology External.RandomTrees.Skorokhod
open scoped NNReal

variable {T : ℝ} {S : Type*} [MetricSpace S]

noncomputable def dyadicTimeIndex (n : ℕ) (t : (Set.Icc (0 : ℝ) T)) :
    Fin (⌈T * (2 : ℝ) ^ n⌉₊ + 1) :=
  ⟨⌈(t : ℝ) * (2 : ℝ) ^ n⌉₊, Nat.lt_succ_of_le
    (Nat.ceil_mono (mul_le_mul_of_nonneg_right t.property.2 (by positivity)))⟩

theorem measurable_dyadicTimeIndex (n : ℕ) :
    Measurable (dyadicTimeIndex (T := T) n) := by
  classical
  let K := ⌈T * (2 : ℝ) ^ n⌉₊ + 1
  let idx (k : ℕ) : Fin K := if h : k < K then ⟨k, h⟩ else ⟨0, Nat.zero_lt_succ _⟩
  have hc : Measurable (fun t : Set.Icc (0 : ℝ) T => ⌈(t : ℝ) * (2 : ℝ) ^ n⌉₊) :=
    (continuous_subtype_val.measurable.mul_const _).nat_ceil
  convert (Measurable.of_discrete (f := idx)).comp hc using 1
  ext t
  have hk : ⌈(t : ℝ) * (2 : ℝ) ^ n⌉₊ < K := (dyadicTimeIndex n t).isLt
  simp [idx, Function.comp_apply, dyadicTimeIndex, hk]

noncomputable def dyadicGridTime (hT : 0 ≤ T) (n : ℕ)
    (k : Fin (⌈T * (2 : ℝ) ^ n⌉₊ + 1)) : Set.Icc (0 : ℝ) T :=
  ⟨min T ((k : ℝ) / (2 : ℝ) ^ n), le_min hT (by positivity), min_le_left _ _⟩

theorem dyadicGridTime_index_le (hT : 0 ≤ T) (n : ℕ) (t : (Set.Icc (0 : ℝ) T)) :
    t ≤ dyadicGridTime hT n (dyadicTimeIndex n t) := by
  change (t : ℝ) ≤ min T ((⌈(t : ℝ) * (2 : ℝ) ^ n⌉₊ : ℝ) / (2 : ℝ) ^ n)
  exact le_min t.property.2 (by rw [le_div_iff₀ (by positivity)]; exact Nat.le_ceil _)

theorem tendsto_dyadicGridTime_index (hT : 0 ≤ T) (t : (Set.Icc (0 : ℝ) T)) :
    Tendsto (fun n => dyadicGridTime hT n (dyadicTimeIndex n t)) atTop (𝓝 t) := by
  let u : NNReal := ⟨t.val, t.property.1⟩
  have hcont : Continuous (fun v : ℝ => min T v) := continuous_const.min continuous_id
  have h := (hcont.tendsto (u : ℝ)).comp
    ((NNReal.continuous_coe.tendsto u).comp (tendsto_dyadicCeilTime u))
  apply tendsto_subtype_rng.2
  change Tendsto (fun n : ℕ => min T ((⌈(t : ℝ) * (2 : ℝ) ^ n⌉₊ : ℝ) / (2 : ℝ) ^ n))
    atTop (𝓝 (min T (t : ℝ))) at h
  rwa [min_eq_right t.property.2] at h

theorem measurable_skorokhod_jointEval_finite (hT : 0 ≤ T) [Finite S]
    [MeasurableSpace S] [BorelSpace S] [MeasurableSpace (D T S)] [BorelSpace (D T S)] :
    Measurable (fun z : D T S × Set.Icc (0 : ℝ) T => z.1 z.2) := by
  let G (n : ℕ) (z : D T S × Set.Icc (0 : ℝ) T) :=
    z.1 (dyadicGridTime hT n (dyadicTimeIndex n z.2))
  have hG (n : ℕ) : Measurable (G n) := by
    let e (z : D T S × Fin (⌈T * (2 : ℝ) ^ n⌉₊ + 1)) :=
      z.1 (dyadicGridTime hT n z.2)
    have he : Measurable e := by
      apply measurable_from_prod_countable_left
      intro k
      change Measurable (fun f : D T S => f (dyadicGridTime hT n k))
      exact measurable_skorokhod_eval_finite _
    exact he.comp (measurable_fst.prodMk ((measurable_dyadicTimeIndex n).comp measurable_snd))
  refine measurable_of_tendsto_metrizable hG (tendsto_pi_nhds.mpr fun z => ?_)
  have hr := (External.RandomTrees.Skorokhod.isCadlag z.1).isRightContinuous z.2
  exact (continuousWithinAt_Ioi_iff_Ici.mp hr).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨tendsto_dyadicGridTime_index hT z.2,
      .of_forall fun n => dyadicGridTime_index_le hT n z.2⟩)

end Rhone.MarkovChain
