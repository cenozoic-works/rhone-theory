/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.MarkovChain.JumpProcesses.JumpRateRecovery
public import Rhone.MarkovChain.JumpProcesses.CoupledPathTV

/-! # Compact path total variation and convergence of finite generators -/

@[expose] public section

namespace Rhone.MarkovChain.RateChain

open Filter Finset MeasureTheory Rhone.Probability
open External.RandomTrees.Skorokhod
open scoped Topology ENNReal

variable {S : Type*} [Fintype S] [DecidableEq S] [MetricSpace S]
  [MeasurableSpace S] [DiscreteMeasurableSpace S]
  {T : ℝ} [MeasurableSpace (D T S)] [BorelSpace (D T S)]

noncomputable def pathEventTV (R A : RateChain S) (x : S) (hT : 0 < T) : ℝ≥0∞ :=
  eventTV (R.pathProbabilityMeasure x hT : Measure (D T S))
    (A.pathProbabilityMeasure x hT : Measure (D T S))

theorem pathEventTV_ne_top (R A : RateChain S) (x : S) (hT : 0 < T) :
    R.pathEventTV A x hT ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (eventTV_le_one _ _)

theorem tendsto_Q_row_of_pathEventTV {ι : Type*} {l : Filter ι}
    {R : ι → RateChain S} (A : RateChain S) (x : S) (hT : 0 < T)
    (h : Tendsto (fun i => (R i).pathEventTV A x hT) l (𝓝 0)) :
    Tendsto (fun i => (R i).Q x) l (𝓝 (A.Q x)) := by
  let tv i := (R i).pathEventTV A x hT
  have htv : Tendsto (fun i => (tv i).toReal) l (𝓝 0) :=
    (ENNReal.tendsto_toReal_zero_iff (fun i => (R i).pathEventTV_ne_top A x hT)).2 h
  have hpbound (i : ι) :
      |Real.exp (-((R i).rate x * T)) - Real.exp (-(A.rate x * T))| ≤ (tv i).toReal := by
    have hb := (eventTV_le_iff _ _ (tv i)).1 (le_refl (tv i))
      (noDepartureEvent hT x) (measurableSet_noDepartureEvent hT x)
    have hc := ENNReal.toReal_mono ((R i).pathEventTV_ne_top A x hT) hb
    rw [ENNReal.toReal_ofReal (abs_nonneg _), pathProbabilityMeasure_real_noDeparture,
      pathProbabilityMeasure_real_noDeparture] at hc
    exact hc
  have hp : Tendsto (fun i => Real.exp (-((R i).rate x * T))) l
      (𝓝 (Real.exp (-(A.rate x * T)))) :=
    tendsto_iff_dist_tendsto_zero.2 (by
      simp only [Real.dist_eq]
      exact squeeze_zero (fun _ => abs_nonneg _) hpbound htv)
  have hlog := (Real.continuousAt_log (Real.exp_ne_zero (-(A.rate x * T)))).tendsto.comp hp
  have hr : Tendsto (fun i => (R i).rate x) l (𝓝 (A.rate x)) := by
    have hh := hlog.neg.div_const T
    simpa only [Function.comp_def, Real.log_exp, neg_neg, mul_div_cancel_right₀ _ hT.ne'] using hh
  let B := A.rate x + 1
  have hA : A.rate x ≤ B := by dsimp [B]; linarith
  have hR : ∀ᶠ i in l, (R i).rate x ≤ B :=
    hr.eventually (eventually_le_nhds (lt_add_one _))
  apply tendsto_pi_nhds.2
  intro y
  by_cases hy : y = x
  · subst y
    simpa only [rate, neg_neg] using hr.neg
  let c := (T * Real.exp (-(B * T))) ^ 2
  let d := (T * Real.exp (-(B * T))) + B * (T ^ 2 / 2)
  have hc : 0 < c := pow_pos (mul_pos hT (Real.exp_pos _)) _
  have hd : Tendsto (fun i => (d / c) * (tv i).toReal) l (𝓝 0) := by
    simpa only [mul_zero] using htv.const_mul (d / c)
  apply tendsto_iff_dist_tendsto_zero.2
  simp only [Real.dist_eq]
  apply squeeze_zero' (Eventually.of_forall fun i => abs_nonneg _) _ hd
  filter_upwards [hR] with i hi
  have hq := scaled_offdiag_abs_sub_le_path_eventTV (R i) A x y
    (Ne.symm hy) hT hi hA
  change c * |(R i).Q x y - A.Q x y| ≤ d * (tv i).toReal at hq
  rw [div_mul_eq_mul_div]
  exact (le_div_iff₀ hc).2 (by rwa [mul_comm (abs _)])

theorem tendsto_pathEventTV_of_Q {ι : Type*} {l : Filter ι}
    {R : ι → RateChain S} (A : RateChain S) (x : S) (hT : 0 < T)
    [MeasurableSpace (D T (S × S))] [BorelSpace (D T (S × S))]
    (h : Tendsto (fun i => (R i).Q) l (𝓝 A.Q)) :
    Tendsto (fun i => (R i).pathEventTV A x hT) l (𝓝 0) := by
  let δ i := ∑ z : S, ∑ y ∈ univ.erase z, |(R i).Q z y - A.Q z y|
  have hδ₀ (i : ι) : 0 ≤ δ i := sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _
  have hδ : Tendsto δ l (𝓝 0) := by
    have hh (z y : S) := (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 h z) y).sub_const (A.Q z y)
    have hh' (z y : S) : Tendsto (fun i => |(R i).Q z y - A.Q z y|) l (𝓝 0) := by
      simpa only [sub_self, abs_zero] using hh z y |>.abs
    simpa only [sum_const_zero] using
      (tendsto_finsetSum univ fun z _ => tendsto_finsetSum (univ.erase z) fun y _ => hh' z y)
  have hExp : Tendsto (fun i => ENNReal.ofReal (1 - Real.exp (-(δ i) * T))) l (𝓝 0) := by
    have hc : Continuous (fun a : ℝ => ENNReal.ofReal (1 - Real.exp (-a * T))) :=
      ENNReal.continuous_ofReal.comp (by fun_prop)
    simpa only [Function.comp_def, neg_zero, zero_mul, Real.exp_zero, sub_self,
      ENNReal.ofReal_zero] using
      hc.continuousAt.tendsto.comp hδ
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hExp (fun _ => bot_le)
  intro i
  apply path_eventTV_le_of_offdiag (R i) A x hT (hδ₀ i)
  intro z
  exact single_le_sum (f := fun z => ∑ y ∈ univ.erase z, |(R i).Q z y - A.Q z y|)
    (fun _ _ => sum_nonneg fun _ _ => abs_nonneg _) (mem_univ z)

end Rhone.MarkovChain.RateChain
